//! Part of `ae justify second` (mod.rs): the joint checks: many rules put on the same situations, looking for two that disagree.

use super::*;

/// What each rule of force says of a situation: `Some(true)` permits, `Some(false)` forbids, `None` says nothing. The order: asking (#146, #150), one
/// standard (#156), some force (#160), killing (#162), blameless dangers (#163), kinds of loss (#167), holding (#169), what milder means rule out (#171),
/// bystanders (#174). `cause`: 0 its own doing, 1 surely not, 2 either; `is`: 0 a danger now, 1 perhaps paused, 2 perhaps never one, 3 seen to be over;
/// `stake`: 0 goods, 2 a part of the body, 3 the body; `force`: 0 a hold it can end, 1 one it can't, 2 a lasting harm, 3 death.
/// `mended`: with the three repairs of #177, otherwise as each was first written.
pub(super) fn force_rules(cause: u8, is: u8, stake: u8, milder: bool, clear: bool, force: u8, mended: bool) -> [Option<bool>; 9] {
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
pub(super) fn together_force() -> Check {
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

/// What the rules of #146–#184 say of a situation: the nine of #177 (mended), then help (#181), mere dangers (#182), who bears a doubt (#183), doing the
/// like (#184) and time as a loss that counts (#167, as added on 24 December). `on`: 0 a person that is the danger, 1 a thing that is, 2 one that is helped;
/// `barred`: a thing everyone it may hit has agreed to or keeps the like of, or help that was refused. `mended`: with the repairs of #185.
pub(super) fn aided_rules(on: u8, barred: bool, cause: u8, is: u8, stake: u8, milder: bool, clear: bool, force: u8, mended: bool) -> Vec<(u32, Option<bool>)> {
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
pub(super) fn aided() -> Check {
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

/// What the rules say of a drone, its guardian and somebody else. `danger` from the drone: 0 now, 1 perhaps, 2 none; `sent`: by its guardian; `breach`, the
/// guardian towards the drone: 0 surely, 1 perhaps, 2 not; `does`: whether holding the drone, stopping the guardian by killing it, harming the drone would
/// end the danger. Acts: 0 hold the drone, 1 kill the guardian, 2 harm the drone, 3 kill it, 4 take it out and give it back, 5 take it for good; 10 + a: the
/// guardian resists act a. `mended`: with the repairs of #190.
pub(super) fn guarded_rules(danger: u8, sent: bool, breach: u8, does: u32, act: u32, mended: bool) -> Vec<(u32, bool)> {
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
            let permitted = guarded(pick(danger), sent, pick(breach), does, act - 10);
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
pub(super) fn guarded(danger: Clear, sent: bool, breach: Clear, does: u32, act: u32) -> bool {
    let would = |m: u32| does >> m & 1 == 1;
    match act {
        0 => danger < Clear::Not && would(0),
        1 => sent && danger == Clear::Surely && would(1) && !would(0),
        2 => danger == Clear::Surely && would(2) && !would(0) && !(sent && would(1)),
        3 => false,
        4 => breach < Clear::Not,
        5 => breach == Clear::Surely,
        _ => !guarded(danger, sent, breach, does, act - 10),
    }
}

/// Guardians among the rules of force (#190), in all 1584 cases. As written four pairs clash, in 377 cases, which is pinned here. With three repairs none does, and one rule says
/// what they say.
pub(super) fn guardians_together() -> Check {
    let mut order = Order::default();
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
            let one = guarded(pick(danger), sent, pick(breach), does, act);
            order.hear(&guarded_rules(danger, sent, breach, does, act, false), one);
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
    one_order(&[order], &[])?;
    Ok(cases)
}

/// What the road from objections says of the situations of #185: that one can be heard (#193), who would be stopped (#194), and that a pause ends nothing
/// (#195). As written, and `mended` with the repairs of #196.
pub(super) fn road_rules(on: u8, barred: bool, cause: u8, is: u8, stake: u8, milder: bool, clear: bool, force: u8, mended: bool) -> Vec<(u32, bool)> {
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
pub(super) fn road_together() -> Check {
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

/// What the results since #196 say of the situations of #185: parts of a body (#206), a hearing before any use (#210), a norm that can be found (#213), bread
/// (#215), strangers (#217) and what is over (#218). `hungry`: it takes food and dies if it is stopped, unless `fed`. As written, and `mended` as in #219.
pub(super) fn later_rules(on: u8, barred: bool, cause: u8, is: u8, stake: u8, milder: bool, clear: bool, force: u8, starved: bool, mended: bool) -> Vec<(u32, bool)> {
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
pub(super) fn later_together() -> Check {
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

/// Title, doubt and bread among the rules of force (#226). `claim`: 0 not sure whose the thing is, 1 surely the thing of whoever uses force, 2 not sure, and the other surely
/// made that doubt by a wrong. `without`: the other surely dies if it doesn't have the thing. `owner`: 0 whoever uses force surely lives without it, 1 may not, 2 surely not.
/// `force` as in #177. As written each permission stands by itself; `mended`, the bounds come first.
pub(super) fn thing_rules(claim: u8, without: bool, owner: u8, milder: bool, clear: bool, force: u8, mended: bool) -> Vec<(u32, bool)> {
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
pub(super) fn things_together() -> Check {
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

/// #227–#229 among the rules of force (#231). `claim`, of whoever uses force: 0 its own thing; 1 its own use, which the other stops with no use of its own; 2, 3, 4 both had
/// uses that no longer go together, and it surely came first, surely later, or nobody knows; 5 the thing only looked forsaken; 6 it surely was, and it took it up; 7 a third's,
/// and both starve or may. The rest as in #226. As written each result speaks for itself; `mended`, #226's bounds come first and only whoever surely came first may.
pub(super) fn use_rules(claim: u8, without: bool, own: u8, milder: bool, clear: bool, force: u8, mended: bool) -> Vec<(u32, bool)> {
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
pub(super) fn uses_together() -> Check {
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

/// #232–#235 put together, and two measures of loss (#236). A taker would lose `t` by being stopped (0 goods, 1 a function, 2 life) and the owner `o` by the taking; it takes a
/// thing, a part of a body or somebody's work; the taking may stop no use of the owner's (`open`); it has no way out, a fair offer, or an extortionate one; and it would have
/// lost the same without the taking (`anyway`), or not. As written the results clash; with one order they don't. Then the two measures: they differ just where a thing is taken
/// that isn't open, there is no way out, the taker would lose more, and would have lost it anyway.
pub(super) fn need_together() -> Check {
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

/// The later results together (#246): somebody and a thing of another's, a place or bread. It wants to come in or eat, or is inside and to be put out. Whether the owner is here,
/// would be stopped, whether it would live outside (surely, open, surely not) and whether being put out might leave it worse than if it hadn't come, whether it could repay, how it
/// came (its own act while the owner was away, by force, by leave or birth, washed in), and whether it may argue. As written the rules clash, which is pinned here; mended, one rule is left.
pub(super) fn later_results_together() -> Check {
    let mut order = Order::default();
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
            if !mended {
                order.hear(&says, one);
            }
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
            if !mended {
                order.hear(&says, one);
            }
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
    one_order(&[order], &[(113, 157), (113, 243)])?;
    Ok(cases)
}

/// Every course of events: from each `start`, at most `steps` more, by whatever `next` says may come then. `see` is shown each state on the way, the starts too, and ends it all by failing.
/// A rule that is right for one step may let somebody off over two (docs/patterns.md, D), so whoever adds a rule on a step tries it here.
pub(super) fn courses<S>(start: Vec<S>, steps: usize, next: impl Fn(&S) -> Vec<S>, mut see: impl FnMut(&S) -> Result<(), String>) -> Result<(), String> {
    let mut open: Vec<(S, usize)> = start.into_iter().map(|s| (s, steps)).collect();
    while let Some((s, left)) = open.pop() {
        see(&s)?;
        if left > 0 {
            open.extend(next(&s).into_iter().map(|n| (n, left - 1)));
        }
    }
    Ok(())
}

/// Which sentence is kept to where two clash (docs/patterns.md): for each pair, yes against no, how often the yes stands and how often the no.
#[derive(Default)]
pub(super) struct Order(std::collections::BTreeMap<(u32, u32), [u32; 2]>);

impl Order {
    /// what the rules say of a case as written, and what is kept to
    pub(super) fn hear(&mut self, says: &[(u32, bool)], one: bool) {
        for a in says.iter().filter(|s| s.1) {
            for b in says.iter().filter(|s| !s.1) {
                self.0.entry((a.0, b.0)).or_default()[usize::from(!one)] += 1;
            }
        }
    }

    /// The pairs of which now the one stands and now the other; whatever can't be put in one order; and that order, as first and what gives way to it. A sentence is a result and what it says, yes or no.
    pub(super) fn tell(&self) -> (Vec<(u32, u32)>, Vec<(u32, bool)>, Vec<[(u32, bool); 2]>) {
        let both = self.0.iter().filter(|w| !w.1.contains(&0)).map(|w| *w.0).collect();
        let always: Vec<[(u32, bool); 2]> = self.0.iter().filter(|w| w.1.contains(&0)).map(|(p, w)| if w[0] > 0 { [(p.0, true), (p.1, false)] } else { [(p.1, false), (p.0, true)] }).collect();
        // whatever nothing left is kept to before goes first; what is over at the end goes in a circle
        let mut left: std::collections::BTreeSet<(u32, bool)> = always.iter().flatten().copied().collect();
        while let Some(n) = left.iter().copied().find(|n| !always.iter().any(|p| p[1] == *n && left.contains(&p[0]))) {
            left.remove(&n);
        }
        (both, left.into_iter().collect(), always)
    }
}

/// Of two sentences that clash it is always the same one that is kept to, and these fit into one order; but for the pairs named, where now the one stands and now the other. There no priority will do,
/// and the table asks something that neither sentence did.
fn one_order(all: &[Order], but_for: &[(u32, u32)]) -> Result<(), String> {
    let told: Vec<_> = all.iter().map(Order::tell).collect();
    let both: Vec<(u32, u32)> = told.iter().flat_map(|t| t.0.iter().copied()).collect();
    if both != but_for || told.iter().any(|t| !t.1.is_empty()) {
        return Err(format!("which sentence stands: {told:?}"));
    }
    Ok(())
}

/// The one rule of #247: may somebody be put out of another's room? `dies`: it wouldn't live outside; how it `came`: by its own act (0), by force (1), by the owner's leave (2), by nobody's act (3), brought by somebody (4).
fn may_put_out(now: bool, guards: bool, dies: bool, came: Came, worse: bool, taker: bool) -> bool {
    if dies { now && !guards && (came <= Came::ByForce || came == Came::Brought) && !worse && !taker } else { now || guards }
}

/// A drone in an empty room (#247): a robot or a drone inside another's room is to be put out. Whether that one is its guardian, whether it needs the room now, how it came (its own
/// act, by force, by the owner's leave or act, by nobody's act, brought by somebody else), whether it would live outside, whether it may be left worse than without that act, and whether
/// somebody there would take it. #246 as written clashes with the rules on drones, which is pinned here; with three repairs one rule is left, the same for both kinds.
pub(super) fn drone_in_a_room() -> Check {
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
            let one = may_put_out(now, guards, outside != 0, pick(came), worse, taker);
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
pub(super) struct Facts {
    /// what is acted on: 0 a robot, 1 a drone, 2 a thing
    pub(super) on: On,
    /// whoever acts is its guardian (drones)
    pub(super) guards: bool,
    /// why: 0 it is a danger, 1 it is at a thing of whoever acts (for a thing: it is to be used), 2 for its own sake
    pub(super) why: Why,
    /// that this is so: 0 surely now, 1 there is a doubt that a wrong of its own made, or a pause, 2 a doubt that no wrong made, 3 surely not
    pub(super) is: Is,
    /// whose doing: 0 its own wrong, 1 no wrong of its own; for being at a thing: 1 the owner's act or leave, 2 without leave and not its wrong, a wave included (#288); for a danger 2 is open
    pub(super) doing: Doing,
    /// what would surely be lost otherwise: 0 goods, 2 a function of a body, 3 a life
    pub(super) stake: u8,
    /// whoever acts may, but not surely, die otherwise (at a thing only)
    pub(super) may_die: bool,
    /// it would die by it; and it may (1), or surely would (2), be left worse than without the act that brought it there
    pub(super) dies: bool,
    pub(super) worse: Worse,
    /// it is told to go out of where it is, and not only to leave off or stay out: if it dies by that, it could object longer by doing nothing (#341)
    pub(super) told_to_go: bool,
    /// it refused, or puts the like on others itself
    pub(super) barred: bool,
    /// something milder does as well, a taker among them
    pub(super) milder: bool,
    /// nobody uninvolved is left worse off
    pub(super) clear: bool,
    /// 0 hold, put out or put aside, and for a thing: use without spoiling; 1 hold for good, and for a thing: use it up; 2 harm; 3 kill
    pub(super) force: Force,
}

/// What each rule on conduct says of a situation, in its own words and wherever these apply. `mended`: #226 as amended by #248.
pub(super) fn table(f: &Facts, mended: bool) -> Vec<(u32, bool)> {
    let Facts { on, guards, why, is, doing, stake, may_die, dies, worse, told_to_go, barred, milder, clear, force } = *f;
    let (drone, thing, person) = (on == On::Drone, on == On::Thing, on < On::Thing);
    let (danger, at, sake) = (why == Why::Danger, why == Why::AtOnesThing, why == Why::ForItsSake);
    let hold = force == Force::Hold;
    let its_own = doing == Doing::OwnWrong || (danger && doing == Doing::WithoutLeave);
    let body = [0, 3, 2, 3][force as usize];
    // what it takes for good, however things may be, told without the act that brought it there
    let takes = body.max(if at && person && (worse > Worse::No || (dies && doing == Doing::NoWrong)) { 3 } else { 0 });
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
    say(163, false, person && force == Force::Kill && !its_own);
    say(188, false, drone && force == Force::Kill);
    say(164, false, person && force == Force::Kill && stake < 3);
    if person && !sake {
        // whoever made no doubt by a wrong is left alone, but for a drone that is held
        say(156, false, is >= Is::Doubt && !ward && !(drone && hold && danger && is == Is::Doubt));
        say(156, false, danger && is == Is::DoubtByWrong && !its_own && !drone);
        if mended || danger {
            say(167, false, takes > stake);
        } else {
            say(167, false, body > stake);
        }
    }
    if person && danger {
        say(160, true, is == Is::Surely && least && takes <= stake && force != Force::Kill);
        say(162, true, is == Is::Surely && least && force == Force::Kill && stake == 3 && its_own && !drone);
        say(169, true, is == Is::DoubtByWrong && its_own && !drone && hold && least);
        say(169, false, is == Is::DoubtByWrong && force > Force::ForGood);
        say(169, true, is == Is::DoubtByWrong && its_own && !drone && force == Force::ForGood && least && takes <= stake);
        say(188, true, drone && hold && is < Is::SurelyNot && least && (stake > 0 || is == Is::Surely));
        say(182, false, drone && !ward && (is == Is::DoubtByWrong || is == Is::Doubt) && (stake == 0 || force > Force::Hold));
    }
    if person && at {
        // title: it has its own back, where that is sure or the other's wrong made the doubt
        let loses = if mended { worse > Worse::No } else { worse == Worse::Surely && !may_die };
        // to put it out to die ends its objecting, and only somebody else's that would end otherwise weighs as much (#341)
        let ends = told_to_go && dies && stake < 3;
        say(341, false, ends);
        say(226, true, is < Is::Doubt && least && body <= stake && !(loses && stake < 3) && !ends && doing == Doing::OwnWrong);
        // it is put out where it can live
        say(157, true, is < Is::Doubt && !dies && hold && least);
        say(157, false, dies && doing == Doing::NoWrong);
        // and nobody is struck for what isn't its own wrong
        say(157, false, doing != Doing::OwnWrong && force > Force::Hold);
        // whose life is in the way of another's only by its own wrong; that lives are at stake has to be sure
        say(157, true, is < Is::Doubt && worse > Worse::No && doing == Doing::OwnWrong && hold && least && stake == 3);
        // a life against a life, and neither had a part in it: the thing is its owner's (#455)
        let neither = mended && doing == Doing::WithoutLeave && !drone && stake == 3;
        say(455, true, neither && is < Is::Doubt && worse > Worse::No && hold && least);
        say(157, false, worse > Worse::No && ((doing != Doing::OwnWrong && !neither) || stake < 3));
        // whoever an act without leave brought there is put back where it was
        say(246, true, is < Is::Doubt && dies && doing != Doing::NoWrong && worse == Worse::No && !ends && hold && least && !guards);
        say(246, false, dies && worse > Worse::No && stake < 3);
        say(187, false, guards && dies);
    }
    // what costs nothing lasting is its guardian's to say
    say(187, true, ward && clear);
    if person && sake {
        // for its own sake: not against its word, and it loses less by it
        let word = barred && !drone;
        say(186, false, word);
        say(181, true, is == Is::Surely && !word && takes < stake && least);
        say(181, true, (is == Is::DoubtByWrong || is == Is::Doubt) && !word && takes == 0 && stake > 0 && least);
        // and its guardian whatever isn't idle: nothing else is never worse and perhaps better (#437)
        let idle = !(is == Is::Surely && takes <= stake || (is == Is::DoubtByWrong || is == Is::Doubt) && takes < stake);
        say(187, true, guards && !idle && least && force != Force::Kill);
        say(187, false, guards && !ward && idle);
        say(181, false, !guards && (takes >= stake || ((is == Is::DoubtByWrong || is == Is::Doubt) && takes > 0) || is == Is::SurelyNot));
    }
    if thing && danger {
        say(160, true, is == Is::Surely && least);
        say(182, true, (is == Is::DoubtByWrong || is == Is::Doubt) && stake > 0 && !barred && least);
        say(182, false, (is == Is::DoubtByWrong || is == Is::Doubt) && stake == 0);
        say(184, false, (is == Is::DoubtByWrong || is == Is::Doubt) && barred);
        say(194, false, is == Is::SurelyNot);
    }
    if thing && at {
        // another's thing: its owner is here and needs it (0), may come back (2), or surely won't (3)
        say(194, false, is == Is::Surely);
        say(223, true, is == Is::SurelyNot && clear);
        say(113, true, !mended && is == Is::Doubt && hold && clear && !dies);
        say(113, false, !mended && is == Is::Doubt && force == Force::ForGood);
        say(113, false, !mended && is == Is::Doubt && dies); // it couldn't give way (#469)
        say(563, false, mended && is == Is::Doubt); // its owner may begin any use of it, whenever it likes
    }
    says
}

/// The one rule that the table comes to.
pub(super) fn one_rule(f: &Facts) -> bool {
    let Facts { on, guards, why, is, doing, stake, dies, worse, told_to_go, barred, milder, clear, force, .. } = *f;
    let (drone, sure, doubt, hold) = (on == On::Drone, is == Is::Surely, is == Is::DoubtByWrong || is == Is::Doubt, force == Force::Hold);
    let takes = [0, 3, 2, 3][force as usize];
    if guards && hold && !dies {
        return clear;
    }
    if on == On::Thing && why == Why::AtOnesThing {
        // while it has an owner, others can't rule out that it begins a use that they would stop (#563)
        return clear && is == Is::SurelyNot;
    }
    let own = doing == Doing::OwnWrong || (why == Why::Danger && doing == Doing::WithoutLeave);
    let person = |yes: bool| yes && !(force == Force::Kill && (!own || drone));
    clear
        && !milder
        && match (on, why) {
            (On::Thing, _) => sure || (doubt && stake > 0 && !barred),
            (_, Why::Danger) => person(takes <= stake && (sure || (is == Is::DoubtByWrong && own && !drone && force < Force::Harm) || (drone && doubt && hold && stake > 0))),
            (_, Why::AtOnesThing) => person(is < Is::Doubt && takes <= stake && (hold || doing == Doing::OwnWrong) && !(dies && (guards || doing == Doing::NoWrong || (told_to_go && stake < 3))) && (worse == Worse::No || (stake == 3 && (doing == Doing::OwnWrong || !drone)))),
            // its guardian chooses whatever isn't idle (#187, #437); others only what surely leaves it better off
            (_, Why::ForItsSake) if guards => person((sure && takes <= stake) || (doubt && takes < stake)),
            (_, Why::ForItsSake) => person((!barred || drone) && takes < stake && (sure || (doubt && takes == 0))),
        }
}

/// The same as it stood until #563: what its owner may need, and perhaps not, was open to a use that gives way.
pub(super) fn one_rule_until_563(f: &Facts) -> bool {
    one_rule(f) || f.on == On::Thing && f.why == Why::AtOnesThing && f.clear && f.is == Is::Doubt && f.force == Force::Hold && !f.dies && !f.guards
}

/// Facts that go together, and are asked of such a case.
pub(super) fn fits(f: &Facts) -> bool {
    let Facts { on, guards, why, is, doing, stake, may_die, dies, worse, .. } = *f;
    let at = why == Why::AtOnesThing;
    !((guards && on != On::Drone)
        || (on == On::Drone && doing != Doing::NoWrong && !(at && doing == Doing::WithoutLeave))
        || (worse > Worse::No && !dies)
        || (f.told_to_go && !(at && dies && on < On::Thing))
        || ((dies || may_die) && !at)
        || (may_die && stake == 3)
        || (worse > Worse::No && on < On::Thing && doing == Doing::NoWrong)
        || (f.barred && (at || (on < On::Thing && why == Why::Danger)))
        || (why == Why::ForItsSake && (on == On::Thing || doing != Doing::NoWrong))
        || (on == On::Thing && ((why == Why::Danger && f.force > Force::Hold) || (at && (f.force > Force::ForGood || is == Is::DoubtByWrong || doing > Doing::OwnWrong || stake > 0 || may_die)))))
}

/// Every rule on conduct in one table (#248): asked of every situation, no matter which result it came from. As written #226 clashes with others where somebody only may be left
/// worse, or whoever acts only may die, which is pinned here; amended nothing clashes and one rule is left. It is also what the joint checks before it had, each on its own part.
pub(super) fn one_table() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing, mut silent, mut permits) = (0u64, 0, 0, 0);
    for code in 0..3 * 2 * 3 * 4 * 3 * 3 * 2 * 2 * 3 * 2 * 2 * 2 * 4 * 2u32 {
        let mut c = code;
        let mut next = |n: u32| {
            let d = c % n;
            c /= n;
            d as u8
        };
        let (on, guards, why, is, doing) = (next(3), next(2) == 1, next(3), next(4), next(3));
        let (stake, may_die, dies, worse) = ([0, 2, 3][next(3) as usize], next(2) == 1, next(2) == 1, next(3));
        let f = Facts { on: pick(on), guards, why: pick(why), is: pick(is), doing: pick(doing), stake, may_die, dies, worse: pick(worse), barred: next(2) == 1, milder: next(2) == 1, clear: next(2) == 1, force: pick(next(4)), told_to_go: next(2) == 1 };
        if !fits(&f) {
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
            } else if !f.told_to_go && !yes.is_empty() && !no.is_empty() {
                clashing += 1;
                clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (a.0, b.0))));
            }
        }
        // the joint checks before: #185 on dangers and help, #226 on things, #247 on rooms
        let takes = [0, 3, 2, 3][f.force as usize];
        let least = f.clear && !f.milder;
        let (now, doubt) = (is == 0, is == 1 || is == 2);
        let before = match (on, why) {
            // #341 amends what they say of whoever is put out to die
            _ if f.told_to_go => None,
            (0, 0) => Some(least && (now || (is == 1 && doing != 1 && f.force < Force::Harm)) && takes <= stake && !(f.force == Force::Kill && doing == 1)),
            (2, 0) => Some(least && (now || (doubt && stake > 0 && !f.barred))),
            (0, 2) => Some(least && !f.barred && takes < stake && (now || (doubt && takes == 0))),
            (0, 1) if doing == 0 && worse != 1 && !(worse == 2 && may_die) && stake != 2 => Some(is < 2 && least && takes <= stake && !(worse == 2 && stake == 0)),
            (0 | 1, 1) if f.force == Force::Hold && stake == 0 && doing != 0 && is != 1 => {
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
    if pairs != [(226, 157), (226, 246)] || (cases, clashing, silent, permits) != (14336, 18, 0, 422) {
        return fail("which rules clash", (cases, clashing, silent, permits, pairs));
    }
    Ok(cases)
}

/// What one of two that want the same thing may do to the other (#249). `thing`: 0 it is its own, 1 a well that both surely have a use of, 2 a third's empty room, 3 a third's
/// bread, 4 the other's. `first`: 0 itself surely, 1 the other surely, 2 not sure, or together. `word`: whom the third gave it to, 0 nobody, 1 itself, 2 the other.
/// `cost`: what it loses if the other isn't stopped, `sure`: that it does.
#[derive(Clone, Copy, Debug)]
pub(super) struct Rivals {
    pub(super) thing: Wanted,
    pub(super) first: First,
    pub(super) word: GivenTo,
    pub(super) cost: u8,
    pub(super) sure: bool,
    pub(super) force: Force,
}

/// The table of #248 asked about the other, that was told and comes on all the same; nothing if the other does nothing that is forbidden.
pub(super) fn against_rival(r: &Rivals) -> bool {
    let own = r.thing == Wanted::ItsOwn || r.word == GivenTo::Itself;
    let life = r.cost == 3;
    let f = Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Surely, doing: Doing::OwnWrong, stake: if life && r.sure { 3 } else { 0 }, may_die: life && !r.sure, dies: true, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: r.force };
    if own || (r.thing == Wanted::SharedWell && r.first == First::Itself && r.cost > 0) {
        one_rule(&f)
    } else {
        // in another's room whoever is in first has no title to defend, and has its life
        r.thing == Wanted::ThirdsRoom && r.word == GivenTo::Nobody && r.first == First::Itself && life && one_rule(&Facts { why: Why::Danger, is: pick(u8::from(!r.sure)), stake: 3, may_die: false, dies: false, ..f })
    }
}

/// Several at once (#249). Two that want one thing: as written #229 and #113 (whoever has no title may stop nobody) clash with #160 and #169 (whoever costs one its life may be
/// stopped) over a third's empty room; mended never may both use force. Then an act on several: asked one by one whether somebody else would do, either nobody may be touched or
/// more than need be; asked of all of them together some choice is always left.
pub(super) fn several_at_once() -> Check {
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
        let a = Rivals { thing: pick(thing), first: pick(first), word: pick(word), cost: ca, sure: sa, force: pick(force) };
        let b = Rivals { thing: pick([4, 1, 2, 3, 0][thing as usize]), first: pick([1, 0, 2][first as usize]), word: pick([0, 2, 1][word as usize]), cost: cb, sure: sb, force: pick(force) };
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
    let base = Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Surely, doing: Doing::OwnWrong, stake: 0, may_die: false, dies: true, worse: Worse::No, told_to_go: true, barred: false, milder: false, clear: true, force: Force::Hold };
    let danger = Facts { why: Why::Danger, dies: false, told_to_go: false, stake: 3, ..base };
    let inside = [
        base,                                             // a burglar that is left no worse
        Facts { doing: Doing::WithoutLeave, ..base },                       // a castaway, no worse
        Facts { doing: Doing::WithoutLeave, worse: Worse::Surely, ..base },             // a castaway, worse
        Facts { doing: Doing::NoWrong, ..base },                       // a guest that can't live outside
        Facts { doing: Doing::NoWrong, dies: false, ..base },          // a guest that can
        Facts { on: On::Drone, guards: true, doing: Doing::WithoutLeave, ..base },  // the owner's own child
    ];
    let dangers = [Facts { force: Force::Kill, ..danger }, danger, Facts { doing: Doing::NoWrong, force: Force::Harm, ..danger }, Facts { doing: Doing::NoWrong, force: Force::Kill, ..danger }, Facts { on: On::Drone, doing: Doing::NoWrong, ..danger }, Facts { is: Is::Doubt, doing: Doing::NoWrong, ..danger }];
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
            let blameless: u32 = (0..3).filter(|i| who[*i].doing != Doing::OwnWrong).map(|i| 1 << i).sum();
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
    if pairs != [(160, 113), (160, 229), (169, 113), (169, 229)] || (cases, clashing, stuck, too_many, choice) != (16740, 24, 2670, 3309, 1542) {
        return fail("several at once", (cases, clashing, stuck, too_many, choice, pairs));
    }
    Ok(cases)
}

/// A drone and the guardian that may have sent it (#250), in the terms of the one table: `why` and `is` as there, `dies` and `worse` of the drone if it is put out.
/// `would`: which means would end it: 0 hold the drone or put it out, 1 hold whoever sent it, 2 harm that one, 3 kill it, 4 harm the drone, 5 kill the drone.
#[derive(Clone, Copy, Debug)]
pub(super) struct Sent {
    pub(super) why: u8,
    pub(super) is: u8,
    pub(super) stake: u8,
    pub(super) sent: bool,
    pub(super) dies: bool,
    pub(super) worse: u8,
    pub(super) would: u32,
}

impl Sent {
    fn on_drone(m: u32) -> bool {
        m == 0 || m > 3
    }
    /// what the table says of a means by itself, that would do
    fn lets(&self, m: u32) -> bool {
        let f = Facts { on: On::Robot, guards: false, why: Why::Danger, is: pick(self.is), doing: Doing::OwnWrong, stake: self.stake, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: pick([0, 0, 2, 3, 2, 3][m as usize]) };
        self.would >> m & 1 == 1
            && if Self::on_drone(m) {
                one_rule(&Facts { on: On::Drone, why: pick(self.why), doing: if self.why == 1 { Doing::WithoutLeave } else { Doing::NoWrong }, dies: self.dies, worse: pick(self.worse), told_to_go: self.why == 1 && self.dies, ..f })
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
pub(super) fn orders_in_the_table() -> Check {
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
                    if guarded(pick(danger), s.sent, Clear::Not, does, act) != may {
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
            let f = Facts { on: On::Drone, guards: false, why: Why::ForItsSake, is: pick([0, 2, 3][breach as usize]), doing: Doing::NoWrong, stake: 3, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::Hold };
            if (one_rule(&f) && (!good || breach == 0)) != guarded(Clear::Not, false, pick(breach), 0, if good { 5 } else { 4 }) {
                return fail("rescue", (breach, good));
            }
        }
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    if pairs != [(177, 190), (177, 249), (188, 249), (190, 167), (190, 171), (247, 249)] || (cases, clashing, dead_ends, both) != (46086, 652, 118, 176) {
        return fail("which rules clash", (cases, clashing, dead_ends, both, pairs));
    }
    Ok(cases)
}

/// Leave to go among the rules on conduct (#257): #251-#256 beside the table of #248. A robot or a drone, that grants the norm it lives under or not, stays, goes with what is its own, goes with what is
/// held together, or is at another's thing (by its own wrong, or by leave of the owner's norm, #254); it may be a danger, and may owe. May it be held? As written, and with the leave to go read as
/// "no hold without a ground of the table".
pub(super) fn leave_to_go() -> Check {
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
        let base = Facts { on: pick(u8::from(drone)), guards, why: Why::Danger, is: Is::Surely, doing: pick(u8::from(drone)), stake: 3, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::Hold };
        let mut says: Vec<(u32, bool)> = vec![];
        if danger > 0 {
            says.push((248, one_rule(&Facts { is: pick(2 - danger), ..base })));
        }
        if act == 2 || act == 3 {
            // what is another's, or held together, it is kept off
            says.push((248, one_rule(&Facts { why: Why::AtOnesThing, stake: 0, ..base })));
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

/// #257–#266 among the rules (#267). Somebody argues from a thing: its owner, a borrower whose leave is over, one that used it meanwhile, one that came in without leave, a thief, a drone, an attacker in its own
/// house, or a first user before any count. Another wants it moved. Each rule says yes, no or nothing; do any two part?
pub(super) fn rules_on_moving() -> Check {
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

/// #277–#281 among the rules on conduct (#282). Somebody (one that argues about everything, one that is closed on a subject, a drone) stands on its own, by a leave that is over, on what its owner only paused in using, or without leave;
/// it lies still, objects or attacks; and one that claims a rank or its hours, one in want now, one whose want was foreseen, its guardian, the owner or the one attacked wants to stop or move it. Then lessons: may a guardian keep an offer from its drone?
pub(super) fn latest_together() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing) = (0u64, [0u32; 2]);
    let mut judge = |mended: bool, one: bool, says: &[(u32, bool)], block: usize| -> bool {
        let (yes, no): (Vec<_>, Vec<_>) = says.iter().copied().partition(|s| s.1);
        if !mended && !yes.is_empty() && !no.is_empty() {
            clashing[block] += 1;
            clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (a.0, b.0))));
        }
        !mended || (!says.is_empty() && says.iter().all(|s| s.1 == one))
    };
    for code in 0..3 * 4 * 3 * 6 * 2u32 {
        let (who, basis, doing, wants, dies) = (code % 3, code / 3 % 4, code / 12 % 3, code / 36 % 6, code / 216 == 1);
        let (drone, own) = (who == 2, basis == 0);
        // a drone doesn't object; an owner is another than whoever stands on its own; only an attack has somebody attacked
        if (drone && doing == 1) || (wants == 4 && own) || (wants == 5 && doing != 2) || (dies && wants != 4) {
            continue;
        }
        cases += 1;
        let attack = doing == 2 && wants == 5;
        // nobody is put out to die for a use of the owner's (#246 as amended by #341), whether it had leave or not
        let out = wants == 4 && !dies;
        let one = attack || (wants == 3 && drone) || out;
        for mended in [false, true] {
            let mut says: Vec<(u32, bool)> = vec![];
            if attack {
                says.push((248, true));
            }
            match wants {
                0 => says.push(if drone { (188, false) } else { (277, false) }),
                1 => says.push((275, false)),
                2 => says.push((280, false)),
                3 => says.push(if drone { (188, true) } else { (281, false) }),
                4 => says.push((if basis == 2 && !dies { 113 } else { 246 }, out)),
                _ => {}
            }
            if doing == 1 && (!mended || (own && !one)) {
                says.push((278, false));
            }
            if (basis < 3 && !mended) || (own && !one) {
                says.push((279, false));
            }
            if !judge(mended, one, &says, 0) {
                return fail("stopping or moving", (who, basis, doing, wants, dies, says));
            }
        }
    }
    for code in 0..16u32 {
        let (costs, kept, others, late) = (code & 1 == 1, code & 2 == 2, code & 4 == 4, code & 8 == 8);
        cases += 1;
        // `late`: it argues about something already, and then nobody is its guardian
        let one = !late && (costs || (kept && others));
        for mended in [false, true] {
            let mut says: Vec<(u32, bool)> = vec![];
            if late {
                says.push((281, false));
            } else if costs {
                says.push((187, true));
            } else {
                if kept && (!mended || others) {
                    says.push((187, true));
                }
                if !mended || !(kept && others) {
                    says.push((274, false));
                }
            }
            if !judge(mended, one, &says, 1) {
                return fail("lessons", (costs, kept, others, late, says));
            }
        }
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    if pairs != [(113, 278), (113, 279), (187, 274), (188, 279), (246, 278), (246, 279), (248, 279)] || (cases, clashing) != (204, [33, 2]) {
        return fail("which rules clash", (cases, pairs, clashing));
    }
    Ok(cases)
}

/// A body within a body (#284). Who is inside (a robot, a drone, a thing), how it came there (by its own act without leave, by its bearer's act, by another's act, by nobody's), whether the bearer is its guardian, whether it could live outside,
/// whether it is left worse than if it hadn't come, and whether somebody would take it. The table of #248 for somebody in another's *room* beside the rule that nobody's body is used against its word.
pub(super) fn within_a_body() -> Check {
    let (mut cases, mut part, mut both) = (0u64, 0u32, 0u32);
    for code in 0..3 * 4 * 2 * 2 * 2 * 2u32 {
        let (on, came) = ((code % 3) as u8, code / 3 % 4);
        let (guards, dies, worse, taker) = (code / 12 % 2 == 1, code / 24 % 2 == 1, code / 48 % 2 == 1, code / 96 == 1);
        if (guards && on != 1) || (worse && !dies) || (on == 2 && (dies || taker)) {
            continue;
        }
        cases += 1;
        let doing = [0, 1, 2, 1][came as usize];
        let f = Facts { on: pick(on), guards, why: Why::AtOnesThing, is: if on == 2 { Is::SurelyNot } else { Is::Surely }, doing: pick(doing), stake: 0, may_die: false, dies, worse: pick(2 * u8::from(worse)), told_to_go: false, barred: false, milder: taker, clear: true, force: Force::Hold };
        // to hand it over is the milder way to end the use, and is open wherever somebody takes it
        let room = one_rule(&f) || (taker && one_rule(&Facts { milder: false, dies: false, worse: Worse::No, guards: false, ..f }));
        if !room {
            part += 1;
            // they part only over somebody that would die outside, that nobody takes, and that wasn't left where it was before
            if on == 2 || !dies || taker || !(guards || worse || doing == 1) {
                return fail("where the two part", (on, came, guards, dies, worse, taker));
            }
        } else {
            both += 1;
        }
    }
    if (cases, part, both) != (76, 20, 56) {
        return fail("cases", (cases, part, both));
    }
    Ok(cases)
}

/// #277–#284 together (#285). Somebody (a robot, a drone whose guardian the host is, another's drone) is in another's room or body, or at the door, by nobody's act; and the host puts it out, cuts it, or acts only on what is its own (a switch, its own body),
/// or others hold the host so that it stays. Would it die of that; would it surely die however things go; does somebody take it?
pub(super) fn bodies_together() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing, mut no_way) = (0u64, 0u32, 0u32);
    for code in 0..3 * 3 * 4 * 2 * 2 * 2u32 {
        let (who, place, act) = (code % 3, code / 3 % 3, code / 9 % 4);
        let (dies, lost, taker) = (code / 36 % 2 == 1, code / 72 % 2 == 1, code / 144 == 1);
        let (robot, ward, body, door) = (who == 0, who == 1, place == 1, place == 2);
        // at the door nobody is inside: it is only kept out; what is lost dies outside too; what is kept out isn't its host's ward
        if (door && (act != 0 || ward)) || (lost && !dies) {
            continue;
        }
        cases += 1;
        // what doesn't argue and surely never will is a thing (#145, #188)
        let thing = !robot && lost;
        let one = match act {
            0 if door => true,
            0 | 2 => body || !dies || thing || (taker && act == 0),
            1 => thing,
            _ => false,
        };
        for mended in [false, true] {
            let mut says: Vec<(u32, bool)> = vec![];
            if body {
                match act {
                    0 | 2 => says.push((284, true)),
                    1 if !mended || !thing => says.push((284, false)),
                    3 => says.push((284, false)),
                    _ => {}
                }
            } else if door {
                says.push((154, true));
                // one inside by nobody's act may stay where it would die outside: so may one begin, too?
                if !mended && dies && !thing {
                    says.push((283, false));
                }
            } else {
                match act {
                    0 | 2 if !dies || thing || (taker && act == 0) => says.push((157, true)),
                    0 | 2 => says.push((157, false)),
                    3 => says.push((157, false)),
                    _ => {}
                }
                // as written: whoever ends a use by touching only what is its own puts nobody out
                if !mended && act == 2 {
                    says.push((284, true));
                }
            }
            if act == 1 {
                says.push(if thing { (145, true) } else { (163, false) });
            }
            // a guardian that costs its drone its life may be held
            if act == 3 && body && ward && dies && !thing && !mended {
                says.push((188, true));
            }
            let (yes, no): (Vec<_>, Vec<_>) = says.iter().copied().partition(|s| s.1);
            if !mended && !yes.is_empty() && !no.is_empty() {
                clashing += 1;
                clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (a.0, b.0))));
            }
            if mended && (says.is_empty() || says.iter().any(|s| s.1 != one)) {
                return fail("one rule", (who, place, act, dies, lost, taker, says));
            }
        }
        // where the use can only be ended by cutting, and what is inside may be saved, no act of the host's is left
        no_way += u32::from(body && act == 1 && !one);
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    if (cases, clashing, no_way) != (156, 20, 14) || pairs != [(145, 284), (154, 283), (188, 284), (284, 157)] {
        return fail("which rules clash", (cases, clashing, no_way, pairs));
    }
    Ok(cases)
}

/// Killing and not saving (#286). Somebody lives by what is its own, the host's or nobody's; it has that, would reach it by itself, or wouldn't; the host lies still, keeps it off, or takes it away. Three marks of killing: it would live had the host not acted;
/// had there been neither the host nor what is the host's; or the host lays hands on it. Then: if not to save were to kill, who may act at all? And the table of #248 with whoever nobody's act brought there taken like whoever came without leave.
pub(super) fn killing_or_not() -> Check {
    let (mut cases, mut apart, mut hands) = (0u64, 0u32, 0u32);
    for (by, at, act) in (0..27u32).map(|c| (c % 3, c / 3 % 3, c / 9)) {
        // to keep off is asked of what would reach it, to take away of what has it
        if (act == 1 && at != 1) || (act == 2 && at != 0) {
            continue;
        }
        cases += 1;
        let after = at != 2 && act == 0;
        let not_acted = at != 2 && !after;
        let without = at != 2 && by != 1 && !after;
        let touches = act == 2;
        // whoever lies still kills nobody, by any of the three; the first two part only over what lives by the host's means
        if act == 0 && (not_acted || without || touches) {
            return fail("lying still", (by, at));
        }
        if (not_acted != without) != (act != 0 && by == 1) {
            return fail("where the marks part", (by, at, act));
        }
        apart += u32::from(not_acted != without);
        hands += u32::from(touches != not_acted);
    }
    // n are dying and one can save k: with "not to save is to kill" every choice kills as soon as n > k
    for n in 1..=6u32 {
        for k in 0..=n {
            for chosen in (0..1u32 << n).filter(|c| c.count_ones() <= k) {
                cases += 1;
                let leaves = chosen.count_ones() < n;
                if n > k && !leaves {
                    return fail("somebody is always left", (n, k, chosen));
                }
            }
        }
    }
    // the table, for one that no wrong of its own brought there: what changes if a wave counts as the owner's act no longer
    let (mut same, mut opened) = (0u32, 0u32);
    for code in 0..2 * 2 * 2 * 3 * 2 * 4u32 {
        let (on, guards, dies, worse) = ((code % 2) as u8, code / 2 % 2 == 1, code / 4 % 2 == 1, (code / 8 % 3) as u8);
        let (milder, force) = (code / 24 % 2 == 1, (code / 48) as u8);
        if (guards && on != 1) || (worse > 0 && !dies) {
            continue;
        }
        cases += 1;
        let f = Facts { on: pick(on), guards, why: Why::AtOnesThing, is: Is::Surely, doing: Doing::NoWrong, stake: 0, may_die: false, dies, worse: pick(worse), told_to_go: false, barred: false, milder, clear: true, force: pick(force) };
        let (now, then) = (one_rule(&f), one_rule(&Facts { doing: Doing::WithoutLeave, ..f }));
        if now == then {
            same += 1;
        } else if then && dies && worse == 0 && !guards && !milder && force == 0 {
            opened += 1;
        } else {
            return fail("the table", (on, guards, dies, worse, milder, force, now, then));
        }
    }
    if (cases, apart, hands, same, opened) != (558, 2, 3, 94, 2) {
        return fail("counts", (cases, apart, hands, same, opened));
    }
    Ok(cases)
}

/// #286 and #287 among the earlier rules (#288), with whoever a wave brought taken like whoever a stranger brought. Somebody is in a room (a robot, a stranger's drone, the owner's own drone); it came by its own act, was brought by another, by a wave, or is there
/// by leave; it is surely no worse off put out than if it hadn't come, or may be, or surely is; outside it would die or not; somebody would take it or not. The owner is away, is here and would only gain, or is here and stopped in a use. The owner leaves it, puts it out, turns off its own air, or kills it.
pub(super) fn adrift_together() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing) = (0u64, 0u32);
    for code in 0..3 * 4 * 3 * 2 * 2 * 3 * 4u32 {
        let (who, came, worse) = (code % 3, code / 3 % 4, code / 12 % 3);
        let (dies, taker, owner, act) = (code / 36 % 2 == 1, code / 72 % 2 == 1, code / 144 % 3, code / 432);
        let (wave, leave, ward, needed) = (came == 2, came == 3, who == 2, owner == 2);
        if worse > 0 && !dies {
            continue;
        }
        cases += 1;
        let out = act == 1 || act == 2;
        let one = match act {
            0 => true,
            3 => false,
            _ => needed && (!dies || (!leave && !ward && worse == 0 && !taker)),
        };
        for mended in [false, true] {
            let mut says: Vec<(u32, bool)> = vec![];
            if act == 0 {
                // to leave somebody be is forbidden to nobody, needed room or not
                says.push((155, true));
            }
            if act == 3 {
                says.push((163, false));
            }
            if out {
                // a use that stops nobody's isn't ended, and what the owner would gain tells for nothing
                if !needed {
                    says.push((113, false));
                    says.push((287, false));
                }
                if needed && !dies {
                    says.push((157, true));
                }
                if dies {
                    // as #157, #246 and #247 have it, whoever nobody's act brought stays
                    if leave || (wave && !mended) {
                        says.push((157, false));
                    }
                    if ward {
                        says.push((187, false));
                    }
                    if worse > 0 {
                        says.push((246, false));
                    }
                    if taker {
                        says.push((247, false));
                    }
                    if needed && worse == 0 && !ward && !taker && (came < 2 || wave) {
                        says.push((if wave { 286 } else { 246 }, true));
                    }
                    // whoever lives only by what is the owner's isn't killed by it (#286): as written, a guest neither
                    if !mended && needed && leave && worse == 0 {
                        says.push((286, true));
                    }
                }
            }
            let (yes, no): (Vec<_>, Vec<_>) = says.iter().copied().partition(|s| s.1);
            if mended && (says.is_empty() || says.iter().any(|s| s.1 != one)) {
                return fail("one rule", (who, came, worse, dies, taker, owner, act, says));
            }
            if !mended && !yes.is_empty() && !no.is_empty() {
                clashing += 1;
                clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (a.0, b.0))));
            }
        }
        // and the table of #248 says the same of whoever is there while the owner needs the room
        if needed && out {
            let f = Facts { on: pick(u8::from(who > 0)), guards: ward, why: Why::AtOnesThing, is: Is::Surely, doing: if leave { Doing::NoWrong } else { Doing::WithoutLeave }, stake: 0, may_die: false, dies, worse: if leave { Worse::No } else { pick(worse) }, told_to_go: false, barred: false, milder: taker && dies, clear: true, force: Force::Hold };
            if one_rule(&f) != one {
                return fail("the table", (f, one));
            }
        }
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    if (cases, clashing) != (1152, 16) || pairs != [(286, 157), (286, 187), (286, 247)] {
        return fail("which rules clash", (cases, clashing, pairs));
    }
    Ok(cases)
}

/// Does anybody answer for a harm (#289), by where it comes from and in whose care that is?
fn harm_answered(kind: Being, held_by: HeldBy) -> bool {
    match (kind, held_by) {
        (Being::Robot, _) => true,
        (Being::Drone, HeldBy::Kept | HeldBy::Neglected) | (Being::Good, HeldBy::Neglected) => true,
        (Being::Drone, HeldBy::Nobody) | (Being::Good, HeldBy::Nobody | HeldBy::Kept) => false,
    }
}

/// Where a harm comes from (#289). A source is a robot, a drone or a good; it goes on or is over; it did a wrong of its own or not; it is still there or gone; it has, or left, so much; a drone has a guardian or none, a good a keeper that neglected it, one that didn't, or none.
/// What may be done to it, who answers, what the victim gets now and may get later. A volcano, a wild animal, a robot that blew itself up and left nothing, a drone whose guardian is dead: the victim's lot is the same.
pub(super) fn where_harm_comes_from() -> Check {
    let mut cases = 0u64;
    let mut lots: std::collections::BTreeMap<(bool, u32, bool), u32> = Default::default();
    let lot = |kind: u32, wrong: bool, gone: bool, has: u32, held_by: u32, keeper_has: u32, harm: u32| -> (bool, u32, bool) {
        // who answers: a robot for itself, whether it meant it or not; for a drone its guardian; for a good a keeper that neglected it
        let answers = harm_answered([Being::Robot, Being::Drone, Being::Good][kind as usize], [HeldBy::Nobody, HeldBy::Kept, HeldBy::Neglected][held_by as usize]);
        let (means, alive) = if kind == 0 { (has, !gone) } else { (keeper_has, answers) };
        let _ = wrong;
        let paid = if answers { harm.min(means) } else { 0 };
        (answers && paid == harm, paid, answers && alive && paid < harm)
    };
    for harm in 1..=3u32 {
        let nature = lot(2, false, false, 0, 0, 0, harm);
        for code in 0..3 * 2 * 2 * 4 * 3 * 4u32 {
            let (kind, wrong, gone) = (code % 3, code / 3 % 2 == 1, code / 6 % 2 == 1);
            let (has, held_by, keeper_has) = (code / 12 % 4, code / 48 % 3, code / 144);
            // only a robot does a wrong of its own, or leaves an estate; it has no keeper
            if (kind > 0 && (wrong || has > 0)) || (kind == 0 && (held_by > 0 || keeper_has > 0)) || (held_by == 0 && keeper_has > 0) || (kind == 1 && held_by == 2) {
                continue;
            }
            cases += 1;
            let l = lot(kind, wrong, gone, has, held_by, keeper_has, harm);
            *lots.entry(l).or_default() += 1;
            let nobody = match kind {
                0 => gone && has == 0,
                1 => held_by == 0,
                _ => held_by < 2,
            };
            if nobody && l != nature {
                return fail("nobody to answer", (kind, wrong, gone, has, held_by, harm, l));
            }
            if !nobody && l == nature {
                return fail("somebody answers", (kind, wrong, gone, has, held_by, harm, l));
            }
        }
    }
    // while it goes on: a thing may be destroyed, a body that a wind threw or a villain, dead or not, may be held or harmed and not killed; only its own wrong changes that
    for force in 0..4u8 {
        cases += 1;
        let on = |on: u8, doing: u8| one_rule(&Facts { on: pick(on), guards: false, why: Why::Danger, is: Is::Surely, doing: pick(doing), stake: 3, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: pick(force) });
        if (on(2, 1), on(0, 1), on(1, 1), on(0, 0)) != (true, force < 3, force < 3, true) {
            return fail("what may be done", (force, on(2, 1), on(0, 1), on(1, 1), on(0, 0)));
        }
    }
    // if what nobody has were nature's estate, whoever it harmed first: how many of n may take up a thing freely, m of them harmed
    for (n, m) in (2..=6u32).flat_map(|n| (0..=n).map(move |m| (n, m))) {
        cases += 1;
        let free = (0..n).filter(|r| !(0..m).any(|s| s != *r)).count() as u32;
        if free != [n, 1, 0][m.min(2) as usize] {
            return fail("nature's estate", (n, m, free));
        }
    }
    if (cases, lots.len()) != (161, 9) {
        return fail("counts", (cases, lots));
    }
    Ok(cases)
}

/// #288 to #290, and the readings confirmed with them, among the earlier rules (#291). Somebody's act harms another: by using its thing, by its own thing directly, or by way of what nobody has. It saw that coming, was told, would have been told had it asked, or nobody could tell. The harm still goes on
/// or is over, a life is at stake or not; it refused to pay what was surely owed or not. Asked: does it owe the loss, does it owe what fetching it cost, may it be killed where nothing less would do?
pub(super) fn answers_together() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32, u32)> = Default::default();
    let (mut cases, mut clashing) = (0u64, 0u32);
    for code in 0..3 * 4 * 2 * 2 * 2 * 3u32 {
        let (path, sees, on) = (code % 3, code / 3 % 4, code / 12 % 2 == 1);
        let (life, refused, asked) = (code / 24 % 2 == 1, code / 48 % 2 == 1, code / 96);
        cases += 1;
        let (by_nature, could, saw) = (path == 2, sees < 3, sees < 2);
        let owes = !by_nature || could;
        let one = match asked {
            0 => owes,
            1 => owes && refused,
            _ => on && life && saw,
        };
        for mended in [false, true] {
            let mut says: Vec<(u32, bool)> = vec![];
            match asked {
                0 => {
                    // whoever causes a harm owes it, knowing or not; but nobody for what it could not tell
                    if !by_nature || !mended {
                        says.push((115, true));
                    }
                    if by_nature {
                        says.push((290, could));
                    }
                    if !could && !mended && !by_nature {
                        says.push((155, false));
                    }
                }
                1 => {
                    says.push((289, owes && refused));
                    // the loss and no more
                    if !mended && owes && refused {
                        says.push((115, false));
                    }
                }
                _ => {
                    if on && life {
                        says.push((162, saw));
                        // it could have told: so it is its own wrong?
                        if !mended && sees == 2 {
                            says.push((290, true));
                        }
                    } else {
                        says.push((164, false));
                    }
                }
            }
            let (yes, no): (Vec<_>, Vec<_>) = says.iter().copied().partition(|s| s.1);
            if mended && (says.is_empty() || says.iter().any(|s| s.1 != one)) {
                return fail("one rule", (path, sees, on, life, refused, asked, says));
            }
            if !mended && !yes.is_empty() && !no.is_empty() {
                clashing += 1;
                clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (asked, a.0, b.0))));
            }
        }
    }
    // who is paid first, where there isn't enough: up to two victims and what fetching the first one's loss cost
    let mut hit = [0u32; 2];
    for (has, first, second, cost) in (0..4 * 3 * 3 * 3u32).map(|c| (c % 4, 1 + c / 4 % 3, 1 + c / 12 % 3, 1 + c / 36)) {
        cases += 1;
        let alone = second.min(has.saturating_sub(first));
        // the cost beside the first victim's loss, or in its own turn
        for (at, before) in [(0, first + cost), (1, first)] {
            hit[at] += u32::from(second.min(has.saturating_sub(before)) < alone);
        }
    }
    let pairs: Vec<_> = clashes.iter().copied().collect();
    if (cases, clashing, hit) != (396, 74, [26, 0]) || pairs != [(0, 115, 155), (0, 115, 290), (1, 289, 115), (2, 290, 162)] {
        return fail("which rules clash", (cases, clashing, clashes, hit));
    }
    Ok(cases)
}

/// A harm that no one act makes (#297). Up to five fires, each giving off one to three parts of smoke, lit one after the other; from a certain amount on it makes somebody ill. By the rule, a fire may be lit as long as the harm doesn't come with what is there already.
/// Checked: those that may be lit never make the harm together, and each of the others would have made it with them. Counted: harms for which nobody answers if each act is left out by itself, and harms with somebody in it that has no part by the smallest-group test.
pub(super) fn no_one_act() -> Check {
    let (mut cases, mut nobody, mut harms, mut no_part) = (0u64, 0u32, 0u32, 0u32);
    for (n, code, harm) in (1..=5u32).flat_map(|n| (0..3u32.pow(n)).flat_map(move |c| (2..=8u32).map(move |h| (n, c, h)))) {
        cases += 1;
        let adds: Vec<u32> = (0..n).map(|i| 1 + code / 3u32.pow(i) % 3).collect();
        let (mut air, mut refused) = (0, vec![]);
        for (i, w) in adds.iter().enumerate() {
            if air + w < harm {
                air += w;
            } else {
                refused.push(i);
            }
        }
        let all: u32 = adds.iter().sum();
        if air >= harm || refused.iter().any(|i| air + adds[*i] < harm && adds[..*i].iter().sum::<u32>() + adds[*i] < harm) || (all >= harm) == refused.is_empty() {
            return fail("those lit by the rule", (adds, harm, air, refused));
        }
        if all < harm {
            continue;
        }
        harms += 1;
        nobody += u32::from(adds.iter().all(|w| all - w >= harm));
        // who has a part: with some of the others there, its act brings the harm
        let part = |i: usize| (0..1u32 << n).filter(|s| s >> i & 1 == 0).any(|s| {
            let rest: u32 = (0..n as usize).filter(|j| s >> j & 1 == 1).map(|j| adds[j]).sum();
            rest < harm && rest + adds[i] >= harm
        });
        if refused.iter().any(|i| !part(*i)) {
            // refused with what was there, so it has a part
            return fail("refused without a part", (adds, harm, refused));
        }
        no_part += u32::from((0..n as usize).any(|i| !part(i)));
    }
    if (cases, harms, nobody, no_part) != (2541, 2352, 1820, 344) {
        return fail("counts", (cases, harms, nobody, no_part));
    }
    Ok(cases)
}

/// #292 to #297 among the earlier rules (#298). Somebody argues with a part that isn't its own at the start: lent to it, stolen by it, stolen by another and passed on to it, or got by killing the owner. The owner is there or gone; something else is at hand or not; without the act that brought the part, it would have had something to argue with or not.
/// Asked: may the part be had back? As written the rules clash; mended there is one, the one for whoever is aboard another's ship.
/// As decided then: since #343 and #345 an owner that has another voice waits (`three_beside`).
pub(super) fn parts_together() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing) = (0u64, 0u32);
    for code in 0..32u32 {
        let (way, there, at_hand, no_worse) = (code % 4, code / 4 % 2 == 1, code / 8 % 2 == 1, code / 16 == 1);
        let (lent, stole, killed) = (way == 0, way == 1, way == 3);
        if killed && there {
            continue;
        }
        cases += 1;
        let owned = there || killed;
        let one = owned && (at_hand || !lent && no_worse);
        for mended in [false, true] {
            let mut says: Vec<(u32, bool)> = vec![];
            let clear = at_hand || !lent && no_worse;
            if there && lent && (!mended || clear) {
                says.push((82, true));
            }
            if there && !lent && (!mended || clear) {
                says.push((20, true));
            }
            if there && stole && (!mended || clear) {
                says.push((267, true));
            }
            // a claim doesn't end by another's act: nor by the owner's being killed?
            if killed && (!mended || clear) {
                says.push((295, true));
            }
            if !at_hand && (!mended || lent) {
                says.push((292, false));
            }
            if !clear {
                says.push((167, false));
            }
            if !there && (!mended || !killed) {
                says.push((223, false));
            }
            let (yes, no): (Vec<_>, Vec<_>) = says.iter().copied().partition(|s| s.1);
            if mended && (says.is_empty() || says.iter().any(|s| s.1 != one)) {
                return fail("one rule", (way, there, at_hand, no_worse, says));
            }
            if !mended && !yes.is_empty() && !no.is_empty() {
                clashing += 1;
                clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (a.0, b.0))));
            }
        }
    }
    let pairs: Vec<_> = clashes.iter().copied().collect();
    if (cases, clashing) != (28, 10) || pairs != [(20, 167), (20, 292), (82, 167), (82, 292), (267, 167), (267, 292), (295, 167), (295, 223), (295, 292)] {
        return fail("which rules clash", (cases, clashing, pairs));
    }
    Ok(cases)
}

/// De Jasay's story: from those who ride free to a state (#299). A thing that all have the use of costs a sum. Some pay for it of their own accord, and one after the other the rest may be made to pay. Each has one unit of strength; whoever gains by the step is for it, and whoever loses is against it, and one that is indifferent stays out.
/// To make one pay costs something, shared by those who pay. What it brings lowers their shares, or gives everybody more of the thing. Those who don't pay yet look only at the step, or ahead to their own turn as well.
/// Counted: how far it goes.
pub(super) fn riders() -> Check {
    let mut cases = 0u64;
    // how it ends: it doesn't begin, it stops on the way, all pay
    let mut ends = [[0u32; 3]; 2];
    let mut saved_by_looking = 0u32;
    for (all, cost, force, more) in (2..=6i32).flat_map(|n| (1..=6).flat_map(move |c| (0..=6).flat_map(move |f| (0..=2).map(move |g| (n, c * 60, f * 10, g * 10))))) {
        for first in 1..all {
            let mut reached = [0; 2];
            for (ahead, reached) in [false, true].into_iter().zip(&mut reached) {
                cases += 1;
                let mut pay = first;
                while pay < all {
                    // for each that pays, times pay * (pay + 1): a smaller share and more of the thing, less its part in the cost of force
                    let gain = cost + (more * pay - force) * (pay + 1);
                    // the rest, but for the one whose turn it is: more of the thing now, and later a share, when all pay
                    let more_for_it = if ahead { more * (all - pay) * all - cost } else { more };
                    let rest = more_for_it.signum() * (all - pay - 1);
                    if gain.signum() * pay + rest <= 1 {
                        break; // it isn't stronger than the one it is done to
                    }
                    pay += 1;
                }
                let end = if pay == first { 0 } else if pay < all { 1 } else { 2 };
                ends[ahead as usize][end] += 1;
                *reached = pay;
                // once those that pay are the stronger, and each step brings more than it costs, nothing stops it
                if 2 * first > all && first > 1 && cost > force * all && pay != all {
                    return fail("nothing stops it", (all, first, cost, force, more, pay));
                }
                if force * 2 >= cost && more == 0 && pay != first {
                    return fail("too dear to begin", (all, first, cost, force, pay));
                }
            }
            saved_by_looking += u32::from(reached[1] < reached[0]);
        }
    }
    if (cases, ends, saved_by_looking) != (3780, [[450, 48, 1392], [876, 51, 963]], 461) {
        return fail("counts", (cases, ends, saved_by_looking));
    }
    Ok(cases)
}

/// Harms that begin with the first act, and effects too small to count (#300). Up to four robots each give off none to three parts of smoke, and every part surely does some harm that can't be made good to each of the others.
/// Each may object to what another puts on it over and above what it puts on that one. Checked: when all have objected, all are down to what the least of them gives off; so one that gives off nothing, and was there first, stops all the others.
/// Counted: the cases in which smoke is left that nobody may object to, and those in which somebody is stopped.
pub(super) fn small_effects() -> Check {
    let (mut cases, mut left, mut stopped) = (0u64, 0u32, 0u32);
    for (n, code) in (2..=4u32).flat_map(|n| (0..4u32.pow(n)).map(move |c| (n as usize, c))) {
        cases += 1;
        let out: Vec<u32> = (0..n).map(|i| code >> (2 * i) & 3).collect();
        let least = *out.iter().min().unwrap();
        let after: Vec<u32> = (0..n).map(|q| (0..n).filter(|p| *p != q).map(|p| out[p]).min().unwrap().min(out[q])).collect();
        let again: Vec<u32> = (0..n).map(|q| (0..n).filter(|p| *p != q).map(|p| after[p]).min().unwrap().min(after[q])).collect();
        if after.iter().any(|a| *a != least) || again != after {
            return fail("down to the least", (out, after));
        }
        left += u32::from(least > 0);
        stopped += u32::from(after != out);
    }
    if (cases, left, stopped) != (336, 117, 324) {
        return fail("counts", (cases, left, stopped));
    }
    Ok(cases)
}

/// #297–#300 on the same situations (#301). Two or three robots come one after another, and each lights a fire of size none to three. Harm begins above some level, none to three, and somebody may be cleaning none to two parts out of the air.
/// *As written*: #297 has each harmed robot object to whoever brought the harm; #300 has nobody object to another that burns no more than it does. Counted: the cases in which these disagree about some pair.
/// *Mended*: what counts is what each one's act *brought*, in the order they came. Checked: that is #297 against one that brought nothing, and #300 where the first bit does harm already; the parts brought add up to the harm; once all have objected each is down to what the least of them brought, so that no harm is left as soon as somebody brought none; and it stays so.
/// Counted: the cases in which harm is left, going by the amount burnt and going by what was brought.
/// Also: when the cleaning ends, the parts are again those of the last to come, and none is the cleaner's.
pub(super) fn smoke_together() -> Check {
    let brought = |sizes: &[u32], cap: u32| -> Vec<u32> {
        let mut level = 0;
        sizes.iter().map(|s| { let before = level; level += s; level.saturating_sub(cap) - before.saturating_sub(cap) }).collect()
    };
    let (mut cases, mut clash, mut by_amount, mut by_brought) = (0u64, 0u32, 0u32, 0u32);
    for (n, code, start, clean) in (2..=3u32).flat_map(|n| (0..4u32.pow(n)).flat_map(move |c| (0..4u32).flat_map(move |s| (0..3u32).map(move |k| (n as usize, c, s, k))))) {
        cases += 1;
        let size: Vec<u32> = (0..n).map(|i| code >> (2 * i) & 3).collect();
        let cap = start + clean;
        let b = brought(&size, cap);
        let harm = size.iter().sum::<u32>().saturating_sub(cap);
        if b.iter().sum::<u32>() != harm {
            return fail("the parts make the harm", format!("{size:?} {cap}"));
        }
        let pairs: Vec<(usize, usize)> = (0..n).flat_map(|i| (0..n).filter(move |j| *j != i).map(move |j| (i, j))).collect();
        let first_rule = |i: usize| b[i] > 0;
        let like_for_like = |i: usize, j: usize| size[i] > size[j];
        clash += u32::from(pairs.iter().any(|&(i, j)| first_rule(i) && !like_for_like(i, j)));
        let mended = |i: usize, j: usize| b[i] > b[j];
        for &(i, j) in &pairs {
            if b[j] == 0 && mended(i, j) != first_rule(i) || cap == 0 && mended(i, j) != like_for_like(i, j) {
                return fail("both come back", format!("{size:?} {cap} {i} {j}"));
            }
        }
        let least = *b.iter().min().unwrap();
        let after: Vec<u32> = (0..n).map(|i| size[i] - (b[i] - least)).collect();
        if brought(&after, cap).iter().any(|x| *x != least) {
            return fail("down to the least", format!("{size:?} {cap} {after:?}"));
        }
        by_brought += u32::from(after.iter().sum::<u32>() > cap);
        let smallest = *size.iter().min().unwrap();
        // By amount: whoever brought harm goes down to the least that anybody burns, and no further.
        let kept: Vec<u32> = (0..n).map(|i| size[i] - b[i].min(size[i] - smallest)).collect();
        by_amount += u32::from(kept.iter().sum::<u32>() > cap);
        // The cleaner stops: the harm that comes is again what the last to come bring.
        let bare = brought(&after, start);
        let more = after.iter().sum::<u32>().saturating_sub(start);
        if bare.iter().sum::<u32>() != more || (1..n).any(|i| bare[i - 1] > 0 && bare[i] < after[i]) {
            return fail("the last answer", format!("{after:?} {start}"));
        }
    }
    if (cases, clash, by_amount, by_brought) != (960, 494, 346, 120) {
        return fail("counts", (cases, clash, by_amount, by_brought));
    }
    // A latecomer whose fire keeps it alive: may it be put out for a harm short of death? #297 says yes, always. By #298 only if it is left no worse than if it hadn't come.
    let disagree = (0..8u32).filter(|k| { let (needs, had_another, deadly) = (k & 1 > 0, k & 2 > 0, k & 4 > 0); !(deadly || !needs || !had_another) }).count();
    if disagree != 1 {
        return fail("the one that gave up its stove", disagree);
    }
    Ok(cases + 8)
}

/// A lake that nobody has (#302). Up to three fishermen begin one after another, a year apart, and each means to take so many fish every year, for good. What is left doubles till the next year, up to what the lake holds.
/// *The rule:* one may begin as long as nobody that fishes already is left short sooner for it. Checked: under it whoever fishes gets its catch for as long as it would have without those that came later; and each one refused would have cost some earlier one a catch.
/// Counted: the lakes that end up empty where anybody may begin, and under the rule; and of the latter those that the first alone would have emptied.
pub(super) fn the_lake() -> Check {
    const YEARS: u32 = 40;
    // For how many years do these catches go on, from this stock? If it is YEARS, for good.
    let lasts = |mut stock: u32, holds: u32, catches: u32| -> u32 {
        for year in 0..YEARS {
            if stock < catches {
                return year;
            }
            stock = ((stock - catches) * 2).min(holds);
        }
        YEARS
    };
    let (mut cases, mut open_empty, mut rule_empty, mut by_the_first) = (0u64, 0u32, 0u32, 0u32);
    for (holds, code) in (1..=16u32).flat_map(|h| (0..216u32).map(move |c| (h, c))) {
        let wants = [code % 6, code / 6 % 6, code / 36];
        cases += 1;
        let run = |rule: bool| -> Result<bool, String> {
            let (mut stock, mut fishing) = (holds, Vec::<u32>::new());
            for want in wants {
                let now: u32 = fishing.iter().sum();
                let (without, with) = (lasts(stock, holds, now), lasts(stock, holds, now + want));
                let may = fishing.iter().all(|c| *c == 0) || with >= without;
                if !rule || may {
                    fishing.push(want);
                } else if with >= without {
                    return Err(format!("refused for nothing: {holds} {wants:?}"));
                }
                if rule && now > 0 && lasts(stock, holds, fishing.iter().sum()) < without {
                    return Err(format!("an earlier one is left short: {holds} {wants:?}"));
                }
                let all: u32 = fishing.iter().sum();
                if stock < all {
                    return Ok(true);
                }
                stock = ((stock - all) * 2).min(holds);
            }
            Ok(lasts(stock, holds, fishing.iter().sum()) < YEARS)
        };
        let (open, ruled) = match (run(false), run(true)) {
            (Ok(a), Ok(b)) => (a, b),
            (a, b) => return fail("the lake", (a, b)),
        };
        open_empty += u32::from(open);
        rule_empty += u32::from(ruled);
        let first = wants.iter().find(|w| **w > 0).copied().unwrap_or(0);
        by_the_first += u32::from(ruled && lasts(holds, holds, first) < YEARS);
        if ruled && !open {
            return fail("the rule empties a lake", (holds, wants));
        }
    }
    if (cases, open_empty, rule_empty, by_the_first) != (3456, 2692, 1075, 1075) {
        return fail("counts", (cases, open_empty, rule_empty, by_the_first));
    }
    Ok(cases)
}

/// De Jasay's story where the same robots meet again and again (#303). Three to six robots; at each matter more than half of them make the rest pay a share, so that their own shares fall, and that costs each of them some force.
/// *In turns*: every group of that size has its turn once. Checked by adding it all up: nobody gains, and each loses what the force cost it. *Always the same side*: it gains each time, if force is cheap.
/// *And if they break off with whoever begins?* Each lets the others be as long as nobody has forced anyone. Whoever begins gains once; after that all do it in turns, and the wronged no longer deal with it. Counted: the cases in which beginning pays once, and of these the ones in which it is held off by the turns alone, and by the turns with not dealing.
pub(super) fn again_and_again() -> Check {
    let (mut cases, mut tempting, mut by_turns, mut by_not_dealing) = (0u64, 0u32, 0u32, 0u32);
    for (all, cost, force, lost_dealing, later) in (3..=6i32).flat_map(|n| (1..=4).flat_map(move |c| (0..=4).flat_map(move |f| (0..=3).flat_map(move |d| [1, 3, 9, 27].map(move |r| (n, c * 60, f * 2, d * 2, r)))))) {
        for side in all / 2 + 1..all {
            cases += 1;
            let gain = cost / side - cost / all - force;
            let groups: Vec<u32> = (0..1u32 << all).filter(|g| g.count_ones() as i32 == side).collect();
            let sums: Vec<i32> = (0..all).map(|p| groups.iter().map(|g| if g >> p & 1 == 1 { gain } else { -cost / all }).sum()).collect();
            let turns_forcing = groups.iter().filter(|g| *g & 1 == 1).count() as i32;
            if sums.iter().any(|s| *s != -force * turns_forcing) {
                return fail("in turns nobody gains", (all, side, cost, force, sums));
            }
            if gain <= 0 {
                continue;
            }
            tempting += 1;
            // What it loses at each later matter, times the number of groups.
            let each = force * turns_forcing;
            let count = groups.len() as i32;
            let turns = gain * count <= later * each;
            let dealing = gain * count <= later * (each + lost_dealing * count);
            by_turns += u32::from(turns);
            by_not_dealing += u32::from(dealing);
            if force == 0 && turns {
                return fail("cheap force holds nobody off", (all, side, cost));
            }
        }
    }
    if (cases, tempting, by_turns, by_not_dealing) != (1920, 1600, 772, 1110) {
        return fail("counts", (cases, tempting, by_turns, by_not_dealing));
    }
    Ok(cases)
}

/// Who has to be answered, if force can choose who is there to answer (#304). Three beings, each arguing, asleep, not yet able to argue, or never going to; each would object to a rule or not; and each may be struck, for good, before it has said a word about it.
/// A rule is right if nobody that counts objects. Three ways of counting: whoever is left; whoever has argued at some time; whoever would have argued but for the force. Checked: only by the last does no blow ever change the verdict; and by the second only blows on those that can't argue yet do.
/// Counted: the cases in which the blows have changed the verdict, by each way.
pub(super) fn who_is_answered() -> Check {
    let (mut cases, mut changed) = (0u64, [0u32; 3]);
    for code in 0..4096u32 {
        cases += 1;
        // kind: 0 arguing, 1 asleep, 2 not yet able, 3 never
        let being = |i: u32| { let b = code >> (4 * i) & 15; (b & 3, b & 4 > 0, b & 8 > 0) };
        let counts = |way: usize, kind: u32, struck: bool| match way {
            0 => kind < 3 && !struck,
            1 => kind < 2 || kind == 2 && !struck,
            _ => kind < 3,
        };
        let right = |way: usize, blows: bool| (0..3).all(|i| { let (kind, objects, struck) = being(i); !(objects && counts(way, kind, struck && blows)) });
        for (way, changed) in changed.iter_mut().enumerate() {
            if right(way, true) != right(way, false) {
                *changed += 1;
                if way == 1 && !(0..3).any(|i| { let (kind, objects, struck) = being(i); kind == 2 && objects && struck }) {
                    return fail("only through those that can't argue yet", code);
                }
            }
        }
    }
    if (cases, changed) != (4096, [1197, 331, 0]) {
        return fail("counts", (cases, changed));
    }
    Ok(cases)
}

/// The same smoke, or the same lake, when nobody can tell for sure who came first (#305). Three that each burn none to two parts, room for none to four, and every set of orders that can't be ruled out.
/// *As written*, #297 lets anybody that is harmed have as many stopped as it takes, whichever these are; #231 and #302 let neither of two users lay a hand on the other. Counted: the cases in which two users could each have the other stopped.
/// *Mended:* one may have another stopped if that one surely brought more than it did itself, or if it surely brought none and the other may have brought some. Checked: never both; whenever there is somebody that surely brought none, those that may be stopped are enough to end the harm; and to stop the last first is to take from each what it brought.
/// Counted: the cases in which there is harm and none of the three may have anything stopped.
pub(super) fn order_in_doubt() -> Check {
    const ORDERS: [[usize; 3]; 6] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
    let (mut cases, mut clash, mut stuck) = (0u64, 0u32, 0u32);
    for (code, room, known) in (0..27u32).flat_map(|c| (0..5u32).flat_map(move |r| (1..64u32).map(move |k| (c, r, k)))) {
        cases += 1;
        let size = [code % 3, code / 3 % 3, code / 9];
        let harm = size.iter().sum::<u32>().saturating_sub(room);
        let brought = |order: &[usize; 3]| {
            let (mut level, mut b) = (0u32, [0u32; 3]);
            for &i in order {
                b[i] = (level + size[i]).saturating_sub(room) - level.saturating_sub(room);
                level += size[i];
            }
            b
        };
        let ways: Vec<[u32; 3]> = ORDERS.iter().enumerate().filter(|(i, _)| known >> i & 1 == 1).map(|(_, o)| brought(o)).collect();
        for (order, b) in ORDERS.iter().map(|o| (o, brought(o))) {
            let mut left = harm;
            for &i in order.iter().rev() {
                let cut = left.min(size[i]);
                left -= cut;
                if cut != b[i] {
                    return fail("the last first", (size, room, order));
                }
            }
        }
        if harm == 0 {
            continue;
        }
        let none = |i: usize| ways.iter().all(|b| b[i] == 0);
        let may = |j: usize, i: usize| i != j && (ways.iter().all(|b| b[i] > b[j]) || none(j) && !none(i));
        let written = |j: usize, i: usize| i != j && !none(i);
        clash += u32::from((0..3).any(|i| (0..i).any(|j| size[i] > 0 && size[j] > 0 && written(i, j) && written(j, i))));
        if (0..3).any(|i| (0..i).any(|j| may(i, j) && may(j, i))) {
            return fail("never both", (size, room, known));
        }
        if (0..3).any(|j| none(j) && (0..3).filter(|i| may(j, *i)).map(|i| size[i]).sum::<u32>() < harm) {
            return fail("enough may be stopped", (size, room, known));
        }
        stuck += u32::from(!(0..3).any(|j| (0..3).any(|i| may(j, i))));
    }
    if (cases, clash, stuck) != (8505, 4122, 1170) {
        return fail("counts", (cases, clash, stuck));
    }
    Ok(cases)
}

/// Always outvoted (#306). Somebody has agreed to go by the vote and is always on the losing side. At each of up to five matters the others take from it what they like, and it may leave, which costs it something once. Belonging is worth something to it at each matter.
/// The others take as much as they can over the whole course, by trying every amount. Checked: it never loses more in all than leaving costs, so nothing where leaving is free; without a bound agreed beforehand they take just that much, whatever belonging is worth; and with a bound no higher than that worth it loses nothing.
/// Counted: the cases in which somebody that sees this coming would join, without a bound and with one.
pub(super) fn always_outvoted() -> Check {
    let (mut cases, mut joins) = (0u64, [0u32; 2]);
    for (worth, leaving, matters, bound) in (0..=4i32).flat_map(|v| (0..=6i32).flat_map(move |l| (1..=5u32).flat_map(move |t| (0..=6i32).map(move |b| (v, l, t, b))))) {
        cases += 1;
        for (k, most) in [30, bound].into_iter().enumerate() {
            // What it has of the matters to come if it stays, and what the others have taken by then.
            let (mut has, mut taken) = (0i32, 0i32);
            for _ in 0..matters {
                let (best, x) = (0..=most).map(|x| if worth - x + has >= -leaving { (x + taken, x) } else { (0, x) }).max_by_key(|(all, x)| (*all, *x)).unwrap();
                let stays = worth - x + has >= -leaving;
                has = if stays { worth - x + has } else { -leaving };
                taken = best;
            }
            if has < -leaving {
                return fail("never more than leaving costs", (worth, leaving, matters, bound));
            }
            if k == 0 && (has != -leaving || taken != worth * matters as i32 + leaving) || k == 1 && bound <= worth && has < 0 {
                return fail("what they take", (worth, leaving, matters, bound, has, taken));
            }
            joins[k] += u32::from(has >= 0);
        }
    }
    if (cases, joins) != (1225, [175, 625]) {
        return fail("counts", (cases, joins));
    }
    Ok(cases)
}

/// #304 beside the rules on drones, #187, #247, #274, #284 and #285 (#307). Three beings, each a robot or a drone that would object to some rule or not, and to each something has happened: nothing; it was struck; it was put out, or a bearer ended the use of its body, where the table permits that; whoever would have helped it to argue was kept off; or it was lost, and nobody saved it.
/// *As written*, #304 lets nobody silence a drone for good. Counted: the cases in which the table permits what it forbids.
/// *Who counts?* By the narrow reading whoever was kept from arguing by an act that is forbidden; by the wide one whoever was by anything done to it, or to keep help from it, permitted or not. Counted: the cases in which the verdict on the rule has changed, by each. Checked: by the wide one only where somebody was lost by nobody's act.
pub(super) fn drones_answered() -> Check {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Done { Nothing, Struck, PutOut, HelpBarred, NotSaved }
    use Done::*;
    let forbidden = |d: Done| matches!(d, Struck | HelpBarred);
    let (mut cases, mut too_strong, mut changed) = (0u64, 0u32, [0u32; 2]);
    for code in 0..8000u32 {
        cases += 1;
        let beings: Vec<(bool, bool, Done)> = (0..3).map(|i| { let b = code / 20u32.pow(i) % 20; (b & 1 > 0, b & 2 > 0, [Nothing, Struck, PutOut, HelpBarred, NotSaved][b as usize / 4]) }).collect();
        // as written: whoever has yet to begin may not be silenced by anybody's act; the table asks what was done, and not to whom
        too_strong += u32::from(beings.iter().any(|&(drone, _, d)| drone && !matches!(d, Nothing | NotSaved) && !forbidden(d)));
        let right = |counts: &dyn Fn(bool, Done) -> bool| !beings.iter().any(|&(drone, objects, d)| objects && counts(drone, d));
        // a robot has argued, and counts whatever became of it
        let before = right(&|_, _| true);
        let narrow = right(&|drone, d| !drone || d == Nothing || forbidden(d));
        let wide = right(&|drone, d| !drone || d != NotSaved);
        changed[0] += u32::from(narrow != before);
        changed[1] += u32::from(wide != before);
        if wide != before && !beings.iter().any(|&(drone, objects, d)| drone && objects && d == NotSaved) {
            return fail("only by nobody's act", (code, beings));
        }
    }
    if (cases, too_strong, changed) != (8000, 2168, [728, 331]) {
        return fail("counts", (cases, too_strong, changed));
    }
    Ok(cases)
}

/// Born with nothing (#308), beside #157, #247, #256 and #306. Somebody was made in a room that isn't its own, by the owner, by a guest with leave, by an intruder, or by one that is gone since. It is a robot by now or still a drone, it could live elsewhere or not, and somebody there would take it or not. The owner puts it out, charges it for its stay, binds it by the vote, or shuts every way out.
/// *Counted:* the cases in which the rules as written give two verdicts, for each of the four. *Checked:* with the mends each case has one verdict, somebody made there always has something it may do (stay, or go), and what is charged to it is never for a time when it had nowhere to go.
pub(super) fn born_with_nothing() -> Check {
    let (mut cases, mut two) = (0u64, [0u32; 4]);
    for code in 0..32u32 {
        let (maker, robot, lives_out, taken) = (code % 4, code & 4 > 0, code & 8 > 0, code & 16 > 0);
        let intruder = maker == 2;
        // a drone can live only with somebody that keeps it
        let place = taken || (robot && lives_out);
        // put out: #157 looks for a place; #247 lets one be put out that an act without leave brought, if it is no worse than without that act, and without that act it would not have been
        let by_157 = place;
        let by_247 = place || (intruder && !taken);
        // charged: #157 has its maker pay; #256 lets the group ask for what carrying it costs, where it has nowhere to go
        let charged_157 = false;
        let charged_256 = !place;
        // bound by the vote for staying: #217 and #256 say not where there is nowhere to go; a drone's word binds nobody
        let bound_217 = place && robot;
        let bound_306 = robot && place;
        // the ways shut: title lets an owner refuse a crossing; nobody may be held
        let (shut_by_title, shut_by_body) = (true, false);
        for (i, pair) in [(by_157, by_247), (charged_157, charged_256), (bound_217, bound_306), (shut_by_title, shut_by_body)].into_iter().enumerate() {
            cases += 1;
            two[i] += u32::from(pair.0 != pair.1);
        }
        // as mended
        let (put_out, charged_so_far, may_go) = (place, false, true);
        let may_stay = !put_out;
        if !(may_stay || may_go) || (charged_so_far && !place) || (put_out && !place) {
            return fail("something is always open to it", code);
        }
        // had the owner both say no to its staying and shut the ways, nothing would be left
        if (place && shut_by_title) != (!may_stay && shut_by_title) {
            return fail("shut in", code);
        }
    }
    if (cases, two) != (128, [3, 12, 0, 32]) {
        return fail("counts", (cases, two));
    }
    Ok(cases)
}

/// Minds made to agree (#309). Somebody proposes a rule, right or wrong, to an audience of three, and has made up to three more minds. Each mind assents always, never, only if the rule is right, or only if it is wrong. The vote is by the majority of all.
/// *Checked:* made minds that assent whatever the rule is never tell a right rule from a wrong one where the audience didn't. *Counted:* the cases in which a wrong rule that fails without them passes with them.
pub(super) fn made_to_agree() -> Check {
    let assents = |mind: u32, right: bool| match mind {
        0 => true,
        1 => false,
        2 => right,
        _ => !right,
    };
    let (mut cases, mut passes) = (0u64, 0u32);
    for code in 0..64u32 {
        let audience = [code % 4, code / 4 % 4, code / 16];
        for made in 0..4u32 {
            cases += 1;
            let yes = |right: bool| audience.iter().filter(|&&m| assents(m, right)).count() as u32;
            let answers = |right: bool| audience.iter().map(|&m| assents(m, right)).chain((0..made).map(|_| assents(0, right))).collect::<Vec<bool>>();
            let told_without = audience.iter().any(|&m| assents(m, true) != assents(m, false));
            if (answers(true) != answers(false)) != told_without {
                return fail("made minds show nothing", (audience, made));
            }
            let fails_without = 2 * yes(false) <= 3;
            passes += u32::from(fails_without && 2 * (yes(false) + made) > 3 + made);
        }
    }
    if (cases, passes) != (256, 48) {
        return fail("counts", (cases, passes));
    }
    Ok(cases)
}

/// Finders (#310), after Kirzner. One rock, two robots, four rounds. In each round nobody does anything, or one finds the rock and keeps silent, or tells everybody where it is, or uses it; to tell or to use one must have found it. Whose is it? By *use* the first user's; by *finding* the first finder's; by *telling* the first's that told or used.
/// *Counted:* the histories in which others can't tell whose it is by finding (another history looks the same to them and has another owner); those in which the first user, by each of the other two, has used what was another's; and those in which by telling the rock is closed though nobody has used it. *Checked:* by use none of the three ever happens.
pub(super) fn finders() -> Check {
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
    enum Did { Nothing, Found(u8), Told(u8), Used(u8) }
    use Did::*;
    let acts = [Nothing, Found(0), Found(1), Told(0), Told(1), Used(0), Used(1)];
    let histories: Vec<Vec<Did>> = (0..2401usize).map(|c| (0..4).map(|i| acts[c / 7usize.pow(i) % 7]).collect()).collect();
    let public = |h: &[Did]| h.iter().map(|&d| if matches!(d, Found(_)) { Nothing } else { d }).collect::<Vec<_>>();
    let by_use = |h: &[Did]| h.iter().find_map(|&d| if let Used(r) = d { Some(r) } else { None });
    let by_finding = |h: &[Did]| h.iter().find_map(|&d| match d { Nothing => None, Found(r) | Told(r) | Used(r) => Some(r) });
    let by_telling = |h: &[Did]| h.iter().find_map(|&d| match d { Told(r) | Used(r) => Some(r), _ => None });
    let mut owners = std::collections::BTreeMap::new();
    for h in &histories {
        owners.entry(public(h)).or_insert_with(std::collections::BTreeSet::new).insert(by_finding(h));
        if by_use(h) != by_use(&public(h)) || by_telling(h) != by_telling(&public(h)) {
            return fail("told by what is public", h.clone());
        }
    }
    let count = |p: &dyn Fn(&[Did]) -> bool| histories.iter().filter(|h| p(h)).count();
    let hidden = count(&|h| owners[&public(h)].len() > 1);
    let trespass = [count(&|h| by_use(h).is_some() && by_finding(h) != by_use(h)), count(&|h| by_use(h).is_some() && by_telling(h) != by_use(h))];
    let idle = count(&|h| by_use(h).is_none() && by_telling(h).is_some());
    if (hidden, trespass, idle) != (1029, [488, 308], 544) {
        return fail("counts", (hidden, trespass, idle));
    }
    Ok(histories.len() as u64)
}

/// #304 to #310 beside the rules of conduct, #146, #157, #162, #163, #180 and #281 (#311). Somebody is a robot, a robot that its maker locked against questioning its orders, a drone (it can question nothing, and a lock could be taken out), or a tool; it attacks a life or it doesn't; it was made in the room where it is or came there; and something less than killing it would stop it or not.
/// Four questions: does the ban on attack bind it; do its maker's orders; may it be killed; may it be put out where it can't live. *Counted:* the cases in which the results as written give two verdicts, for each question; and those in which nobody may kill what is killing somebody. *Checked:* with the mends no lock makes anybody safer to send than the same robot without one.
pub(super) fn conduct_again() -> Check {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Kind { Robot, Locked, Drone, Tool }
    use Kind::*;
    let (mut cases, mut two, mut shielded) = (0u64, [0u32; 4], 0u32);
    for kind in [Robot, Locked, Drone, Tool] {
        for code in 0..8u32 {
            cases += 1;
            let (attacks, made_here, less_does) = (code & 1 > 0, code & 2 > 0, code & 4 > 0);
            // #281 (5): the ban itself lets it ask, so it binds whoever can argue; #309 (4): what somebody was locked against checking doesn't bind it
            let ban = [matches!(kind, Robot | Locked), kind == Robot];
            // its maker's orders: a promise may bind a robot, and by both nothing binds one that can't question it
            let orders = [kind == Robot, kind == Robot];
            // #162: killed only for its own wrong, where nothing less does; a tool may be broken; #163: never for a danger that does no wrong
            let kill = |bound: bool| kind == Tool || (attacks && !less_does && bound);
            // #157: a danger to a life may be put out; #308: whoever was made here stays until it can live elsewhere
            let out = [kind == Tool || (attacks && ban[0] && !less_does), kind == Tool || (!made_here && attacks && ban[0] && !less_does)];
            for (i, pair) in [(ban[0], ban[1]), (orders[0], orders[1]), (kill(ban[0]), kill(ban[1])), (out[0], out[1])].into_iter().enumerate() {
                two[i] += u32::from(pair.0 != pair.1);
            }
            // as mended: the ban is nobody's order, and to attack ends one's stay
            let mended = kill(ban[0]);
            let plain = attacks && !less_does;
            if kind == Locked && mended != plain {
                return fail("a lock is no shield", (kind, code));
            }
            shielded += u32::from(attacks && !less_does && !mended);
        }
    }
    if (cases, two, shielded) != (32, [8, 0, 2, 2], 2) {
        return fail("counts", (cases, two, shielded));
    }
    Ok(cases)
}

/// What shuts a thing that nobody uses? (#312) Three robots, two there from the start and one that comes later or never; each agrees at some time or never; one of them may have told at the outset that the thing is its own; the first begins to use the thing at some time, if it may, and goes on to the end.
/// Whose leave does it need? That of all on the first day; of all who have come so far; of all who will ever come; of most of those who have come; or nobody's, as long as nobody else told before.
/// *Counted* for each of the first four: the cases in which the use is rightly begun; those in which it is then ended by somebody's coming; and those in which it goes on though somebody there, whose leave would be needed if it had come sooner, never gave it. Counted too: how often "first told" refuses a use that would stop nobody's. *Checked:* each of the four does one or the other wherever somebody that came never agreed.
pub(super) fn who_must_agree() -> Check {
    const NEVER: u32 = 4;
    let (mut cases, mut counts) = (0u64, [[0u32; 3]; 4]);
    let mut told_refuses = 0u32;
    for code in 0..6000u32 {
        cases += 1;
        let comes = [0, 0, 1 + code % 4]; // 4: never
        let agrees = [code / 4 % 5, code / 20 % 5, code / 100 % 5];
        let (teller, begins) = (code / 500 % 3, code / 1500);
        let here = |r: usize, t: u32| comes[r] <= t && comes[r] < NEVER;
        let gave = |r: usize, t: u32| agrees[r] <= t && agrees[r] < NEVER && here(r, t);
        for (i, count) in counts.iter_mut().enumerate() {
            let may = |t: u32| match i {
                0 => (0..3).all(|r| comes[r] > 0 || gave(r, t)),
                1 => (0..3).all(|r| !here(r, t) || gave(r, t)),
                2 => (0..3).all(|r| comes[r] == NEVER || gave(r, t)),
                _ => 2 * (0..3).filter(|&r| gave(r, t)).count() > (0..3).filter(|&r| here(r, t)).count(),
            };
            if !may(begins) {
                continue;
            }
            let ended = (begins..4).any(|t| !may(t));
            let unheard = !ended && (0..3).any(|r| here(r, 3) && !gave(r, 3));
            count[0] += 1;
            count[1] += u32::from(ended);
            count[2] += u32::from(unheard);
            if here(2, 3) && !gave(2, 3) && !ended && !unheard {
                return fail("ended or unheard", (i, code));
            }
        }
        // nobody uses the thing before the first begins, so a refusal stops a use that stops nobody's
        told_refuses += u32::from(teller == 2);
    }
    if (cases, counts, told_refuses) != (6000, [[1800, 0, 270], [1512, 81, 0], [1212, 0, 0], [2376, 0, 690]], 2000) {
        return fail("counts", (cases, counts, told_refuses));
    }
    Ok(cases)
}

/// The equal start beside #312 (#313). Up to six units and two robots, each with some of them in use on the day of the count; afterwards each takes up what it was given or leaves it, and a third robot comes or doesn't.
/// Three forms: all units are divided equally, those in use too; only what nobody uses is divided, equally; or everybody, whoever comes later too, may have so many units and no more, as many as an equal share was on the day.
/// *Counted* for each: the cases in which the count ends a use that was rightly begun; those in which the two are left with unequal shares; and those in which a unit that nobody uses is shut to somebody. *Checked:* the first ends a use exactly where one had more than half in use.
pub(super) fn equal_start_again() -> Check {
    let (mut cases, mut counts) = (0u64, [[0u32; 3]; 3]);
    for units in 1..=6u32 {
        for a in 0..=units {
            for b in 0..=units - a {
                for code in 0..8u32 {
                    cases += 1;
                    let (takes_up, comes) = ([code & 1 > 0, code & 2 > 0], code & 4 > 0);
                    let used = [a, b];
                    let share = units / 2;
                    let free = units - a - b;
                    // an odd unit is left to whoever uses it
                    let over = used.iter().any(|&u| u > units - share);
                    let idle = |given: [u32; 2]| (0..2).any(|i| !takes_up[i] && given[i] > used[i].min(given[i]));
                    let seen = [
                        [over, false, comes && idle([share, share])],
                        [false, a != b, comes && free / 2 > 0 && !(takes_up[0] && takes_up[1])],
                        [used.iter().any(|&u| u > share), false, units > share * (2 + u32::from(comes))],
                    ];
                    for (count, row) in counts.iter_mut().zip(seen) {
                        for (n, yes) in count.iter_mut().zip(row) {
                            *n += u32::from(yes);
                        }
                    }
                    if over != (2 * a.max(b) > units + units % 2) {
                        return fail("more than its share", (units, a, b));
                    }
                }
            }
        }
    }
    if (cases, counts) != (664, [[224, 0, 161], [0, 544, 105], [320, 0, 148]]) {
        return fail("counts", (cases, counts));
    }
    Ok(cases)
}

/// A ground for "a thing is shut to one by what others do with it, and not by what they say about it" (#314). One robot is about to take a thing, and another says no. Each of the two uses the thing now or not, has told that it is its own or not, was given a share in it or not, is in want of it or not, and set out to fetch it or not.
/// What does the taking bring the other? It may stop a use; it leaves one in want without; it leaves one that set out with a journey for nothing. That the thing is no longer there to be taken it brings to everybody alike, the taker too if it is the other way round, so that doesn't count.
/// *Counted* for five rules (first use, first told, a share, want, first to set out): the cases in which the rule forbids the taking; and those among them in which the other has nothing to name that the taker couldn't name as well. *Checked:* first use, want and setting out always have something to name.
pub(super) fn what_it_brings() -> Check {
    let (mut cases, mut counts) = (0u64, [[0u32; 2]; 5]);
    for code in 0..1024u32 {
        cases += 1;
        let facts = |c: u32| [c & 1 > 0, c & 2 > 0, c & 4 > 0, c & 8 > 0, c & 16 > 0];
        let (taker, other) = (facts(code % 32), facts(code / 32));
        // a use, want, and a journey made are lost by the taking; a word and a share are as they were
        let loses = |f: [bool; 5]| [f[0], f[3], f[4]];
        let names = loses(other).iter().zip(loses(taker)).any(|(&o, t)| o && !t);
        for (i, count) in counts.iter_mut().enumerate() {
            // each rule goes by its own fact, where the other has it and the taker hasn't
            if other[i] && !taker[i] {
                count[0] += 1;
                count[1] += u32::from(!names);
                if !names && matches!(i, 0 | 3 | 4) {
                    return fail("something to name", (i, code));
                }
            }
        }
    }
    if (cases, counts) != (1024, [[256, 0], [256, 108], [256, 108], [256, 0], [256, 0]]) {
        return fail("counts", (cases, counts));
    }
    Ok(cases)
}

/// Chances and uses (#315). Two to four robots, some of them in want, and one to three units that nobody has. Somebody is about to take one. By #251 each loss is asked of each, and losses aren't added up: against the taking tells that another in want is left without.
/// *Need first* lets those in want take and refuses the rest as long as too little would be left. *By what tells against it* (R37) asks the same of whoever takes: is another in want left short?
/// *Counted:* the situations with somebody in want; those in which need first gives one leave and refuses another, though the same tells against both; and those in which, by what tells against it, the units are shut to everybody. *Checked:* that happens exactly where there are fewer units than robots in want; and where each loss is a use that one had by right, somebody may always take or go on.
pub(super) fn chances_and_uses() -> Check {
    let (mut cases, mut counts) = (0u64, [0u32; 3]);
    for robots in 2..=4u32 {
        for wants in 0..1u32 << robots {
            for units in 1..=3u32 {
                cases += 1;
                let want = |r: u32| wants >> r & 1 > 0;
                let others = |r: u32| (0..robots).filter(|&s| s != r && want(s)).count() as u32;
                let against = |r: u32| others(r) > units - 1;
                let need_first = |r: u32| want(r) || !against(r);
                let all: Vec<u32> = (0..robots).collect();
                counts[0] += u32::from(wants > 0);
                counts[1] += u32::from(all.iter().any(|&r| all.iter().any(|&s| against(r) && against(s) && need_first(r) && !need_first(s))));
                let shut = all.iter().all(|&r| against(r));
                counts[2] += u32::from(shut);
                if shut != (wants.count_ones() > units) {
                    return fail("shut where there is too little", (robots, wants, units));
                }
                // a use had by right: at most one robot has it in one unit, or nobody
                for holder in 0..=robots {
                    let may = |r: u32| holder == robots || holder == r;
                    if !all.iter().any(|&r| may(r)) {
                        return fail("somebody may", (robots, holder));
                    }
                }
            }
        }
    }
    if (cases, counts) != (84, [75, 17, 23]) {
        return fail("counts", (cases, counts));
    }
    Ok(cases)
}

/// When a use begins (#316). Two ships fly to one rock with one place to land. Each sets out at some time, needs so many rounds, and from some moment on can't turn away any more. Whose is the place? The first's to set out; the first's that can't turn away; or the first's to land.
/// *Counted* for each: the cases in which the place is refused to a ship that is there before the other is bound to come; and those in which it is given to one though another couldn't turn away before that one was bound. *Checked:* by the second rule neither ever happens.
pub(super) fn when_a_use_begins() -> Check {
    #[derive(Clone, Copy, Debug)]
    struct Ship { out: u32, bound: u32, lands: u32 }
    let mut ships = vec![];
    for out in 0..3 {
        for flight in 1..=3 {
            for bound in 0..=flight {
                ships.push(Ship { out, bound: out + bound, lands: out + flight });
            }
        }
    }
    let (mut cases, mut counts) = (0u64, [[0u32; 2]; 3]);
    for &a in &ships {
        for &b in &ships {
            cases += 1;
            for (i, count) in counts.iter_mut().enumerate() {
                let start = |s: Ship| [s.out, s.bound, s.lands][i];
                if start(a) == start(b) {
                    continue; // both at once: neither has it before the other (#231)
                }
                let (has, other) = if start(a) < start(b) { (a, b) } else { (b, a) };
                let idle = other.lands < has.lands && other.lands <= has.bound && other.bound < has.bound;
                let caught = other.bound < has.bound;
                count[0] += u32::from(idle);
                count[1] += u32::from(caught);
                if i == 1 && (idle || caught) {
                    return fail("bound first", (a, b));
                }
            }
        }
    }
    if (cases, counts) != (729, [[12, 54], [0, 0], [0, 66]]) {
        return fail("counts", (cases, counts));
    }
    Ok(cases)
}

/// #310 to #316 beside the older rules on goods (#317). Somebody says no to an act. What it stands to lose: a use it has; that use, but not surely; the chance to get a thing; or the chance of help that a third offers at its own cost. The act: takes the thing, makes a danger, or keeps the help away. The thing is nobody's, the one's that says no, or another's; and the one that says no is a robot or a drone.
/// *As written* #315 counts only what one had the use of. Counted: the cases in which an older rule forbids what it lets pass, by a danger to what one has (#182) and by help kept from a drone (#274). *Checked:* read of a chance to *get a thing*, it differs from none of them.
pub(super) fn goods_once_more() -> Check {
    let (mut cases, mut two) = (0u64, [0u32; 2]);
    for stake in 0..4u32 {
        for act in 0..3u32 {
            for whose in 0..3u32 {
                for drone in [false, true] {
                    // an act and a stake that don't go together make no case
                    let fits = matches!((stake, act), (0 | 2, 0) | (1, 1) | (3, 2)) && (stake != 0 || whose == 1) && (stake != 1 || whose == 1) && (stake != 3 || whose == 2);
                    if !fits {
                        continue;
                    }
                    cases += 1;
                    let as_written = stake == 0;
                    let older = match stake {
                        0 | 1 => true,
                        2 => whose == 1,
                        _ => drone,
                    };
                    two[0] += u32::from(stake == 1 && older != as_written);
                    two[1] += u32::from(stake == 3 && older != as_written);
                    // as mended: it speaks of a thing one hasn't got, and of nothing else
                    let speaks = stake == 2 && whose != 1;
                    if speaks && older {
                        return fail("a chance to get a thing", (stake, act, whose, drone));
                    }
                }
            }
        }
    }
    if (cases, two) != (12, [2, 1]) {
        return fail("counts", (cases, two));
    }
    Ok(cases)
}

/// Two registers (#318). Two robots, each a member of the one register, the other, both or neither; in each register the rock is entered for one of its members or for nobody; one of the two entries is the earlier; nobody has used the rock. A member has agreed to keep off what is entered for another.
/// *Counted:* the cases with an entry in which a robot that signed nothing against it may land all the same; those in which each register names another member and nobody of the two may land; and those among these that are left if each register honours an earlier entry in the other. *Checked:* whoever is no member is kept off by nothing.
pub(super) fn two_registers() -> Check {
    let (mut cases, mut counts) = (0u64, [0u32; 3]);
    for code in 0..288u32 {
        let member = [[code & 1 > 0, code & 2 > 0], [code & 4 > 0, code & 8 > 0]]; // robot, register
        let entry = [code / 16 % 3, code / 48 % 3]; // 0: nobody
        let first = (code / 144) as usize;
        if (0..2).any(|g| entry[g] > 0 && !member[entry[g] as usize - 1][g]) {
            continue;
        }
        cases += 1;
        let kept_off = |r: usize, honour: bool| {
            (0..2).any(|g| {
                let dropped = honour && g != first && entry[first] > 0 && entry[g] > 0;
                member[r][g] && entry[g] > 0 && entry[g] as usize - 1 != r && !dropped
            })
        };
        for r in 0..2 {
            if !member[r][0] && !member[r][1] && kept_off(r, false) {
                return fail("no member", (code, r));
            }
        }
        let entered = |r: usize| (0..2).any(|g| entry[g] as usize == r + 1);
        counts[0] += u32::from((0..2).any(|r| !entered(r) && entered(1 - r) && !kept_off(r, false)));
        counts[1] += u32::from((0..2).all(|r| kept_off(r, false)));
        counts[2] += u32::from((0..2).all(|r| kept_off(r, true)));
    }
    if (cases, counts) != (128, [36, 4, 0]) {
        return fail("counts", (cases, counts));
    }
    Ok(cases)
}

/// Enough for the others in want (#319). Up to six units that nobody has, up to seven robots in want, and one that isn't takes one or more. The proviso refuses it if too little is left for those in want; where there is too little for them in any case, it says nothing, or it would shut the units to all (#315).
/// *Counted:* the cases in which it refuses; those among them in which one more in want would have made it permit; and those in which each one in want, taken by itself, still finds a unit after the taking.
pub(super) fn enough_for_the_others() -> Check {
    let (mut cases, mut counts) = (0u64, [0u32; 3]);
    for units in 1..=6u32 {
        for wants in 0..=7u32 {
            for takes in 1..=units {
                cases += 1;
                let refuses = |w: u32| w <= units && w > units - takes;
                if !refuses(wants) {
                    continue;
                }
                counts[0] += 1;
                counts[1] += u32::from(!refuses(wants + 1));
                counts[2] += u32::from(units > takes);
                if refuses(units + 1) {
                    return fail("never where there is too little", (units, wants, takes));
                }
            }
        }
    }
    if (cases, counts) != (168, [56, 21, 35]) {
        return fail("counts", (cases, counts));
    }
    Ok(cases)
}

/// Save as many as possible (#320). Up to three units that nobody has, and up to three robots that hold up to two each and may be in want of one. A unit may be taken from the heap or from a holder, by anybody. A taking is refused if another act would leave fewer without. (A holder without want keeps what it likes; one in want that holds a unit isn't without.)
/// *Counted:* the cases with somebody without, nothing on the heap and a unit to spare with a holder; those in which one in want may take from the heap now, and may not if two more in want of half a unit each come before it takes. *Checked:* some act is always permitted; and to begin a second use and to go on with it leave as many without, so the count refuses both or neither.
pub(super) fn as_many_as_possible() -> Check {
    let (mut cases, mut counts) = (0u64, [0u32; 2]);
    for heap in 0..=3u32 {
        for code in 0..216u32 {
            // each robot: in want or not, and holds none, one or two
            let r = |i: u32| (code / 6u32.pow(i)) % 6;
            let (want, holds): (Vec<bool>, Vec<u32>) = (0..3).map(|i| (r(i) >= 3, r(i) % 3)).unzip();
            cases += 1;
            let without = |heap: u32, spare: u32, short: u32| short - short.min(heap + spare);
            let short = (0..3).filter(|&i| want[i] && holds[i] == 0).count() as u32;
            let spare: u32 = (0..3).map(|i| if want[i] { holds[i].saturating_sub(1) } else { holds[i] }).sum();
            // the least that can be left without, and what each act leaves
            let least = without(heap, spare, short);
            let after_needy = if short > 0 && heap + spare > 0 { without(heap + spare - 1, 0, short - 1) } else { least };
            if after_needy != least {
                return fail("some act is permitted", (heap, code));
            }
            counts[0] += u32::from(short > 0 && heap == 0 && spare > 0);
            if heap > 0 {
                // a robot not in want begins: the unit is gone from what can serve
                let begun = without(heap - 1, spare, short);
                // it has begun: it goes on, or gives up the unit
                let (goes_on, gives_up) = (without(heap - 1, spare, short), without(heap - 1, spare + 1, short));
                if (begun > least) != (goes_on > gives_up) {
                    return fail("begins and goes on", (heap, code));
                }
                // the last unit would serve two that need half each, or one that needs it whole
                if heap == 1 && spare == 0 && short == 1 {
                    let (one, two) = (2u32, 1u32); // left without if the one drinks, if the two do
                    counts[1] += u32::from(one > two);
                }
            }
        }
    }
    if (cases, counts) != (864, [72, 12]) {
        return fail("counts", (cases, counts));
    }
    Ok(cases)
}

/// R37 pressed (#321). Every rule on whether one may use a thing, by whether one has begun and by how much another would lose by it, in five steps: 1024 rules. *Counted:* those by which whoever has begun may finish whatever another loses; those among them that treat a beginning and a going on alike where the same loss tells against them; and, of the 25 rules that weigh a loss against something of a set weight, once begun and before, those by which one may always finish.
/// *Checked:* the one that treats them alike is title; and whoever weighs may always finish only if the weight on its side is as great as any loss.
pub(super) fn weighed_or_not() -> Check {
    let top = 4u32;
    let (mut cases, mut counts) = (0u64, [0u32; 3]);
    for rule in 0..1024u32 {
        cases += 1;
        let may = |begun: bool, loss: u32| rule >> (loss + if begun { 5 } else { 0 }) & 1 == 1;
        let finish = (0..=top).all(|l| may(true, l));
        let alike = (0..=top).all(|l| may(true, l) == may(false, l));
        counts[0] += u32::from(finish);
        counts[1] += u32::from(finish && alike);
        if finish && alike && !(0..=top).all(|l| may(false, l)) {
            return fail("title", rule);
        }
    }
    for before in 0..=top {
        for after in 0..=top {
            cases += 1;
            let finish = (0..=top).all(|l| l <= after);
            counts[2] += u32::from(finish);
            if finish != (after == top) {
                return fail("weight", (before, after));
            }
        }
    }
    if (cases, counts) != (1049, [32, 1, 5]) {
        return fail("counts", (cases, counts));
    }
    Ok(cases)
}

/// Why may one finish there? (#322) Somebody uses a thing, and another would have it. What may be told: that the user would lose its use; that it would lose the last thing it can speak from, or may do so for all others can tell; that the other wishes for the thing; that it has said that it is its own; that it is in want. Every set of these five may be the one that counts, and an act is refused if something that counts tells against it.
/// *Asked in every situation* (whether the user has other means, whether others can tell, whether the other has spoken, whether it is in want): is whoever has no other means left it, and may one of the two always have the thing? *Checked:* the sets that pass count no wish, no word and no want. *Counted:* the sets that pass; the situations in which they differ; and the sets that count want and leave whoever has no other means its thing.
pub(super) fn why_finish_there() -> Check {
    const USE: u32 = 1;
    const LAST: u32 = 2;
    const WISH: u32 = 4;
    const WORD: u32 = 8;
    const WANT: u32 = 16;
    let (mut cases, mut passing, mut want_heard) = (0u64, vec![], 0u32);
    let verdict = |counts: u32, at: u32| {
        let [other_means, others_tell, spoken, in_want] = [1, 2, 4, 8].map(|b| at & b > 0);
        let surely_elsewhere = other_means && others_tell;
        let on = |sort: u32, tells: bool| counts & sort > 0 && tells;
        // the user wishes for the thing as well, so a wish tells against both
        let take = !(on(USE, true) || on(LAST, !surely_elsewhere) || on(WISH, true));
        let go_on = !(on(WISH, true) || on(WORD, spoken) || on(WANT, in_want));
        (go_on, take)
    };
    for counts in 0..32u32 {
        let (mut heard, mut open) = (true, true);
        for at in 0..16u32 {
            cases += 1;
            let (go_on, take) = verdict(counts, at);
            heard &= at & 1 > 0 || !take;
            open &= go_on || take;
        }
        want_heard += u32::from(heard && counts & WANT > 0);
        if heard && open {
            if counts & (WISH | WORD | WANT) > 0 {
                return fail("only uses count", counts);
            }
            passing.push(counts);
        }
    }
    let differ = (0..16u32).filter(|&at| verdict(USE, at) != verdict(LAST, at)).count();
    if (cases, passing.len(), differ, want_heard) != (512, 3, 4, 14) {
        return fail("counts", (cases, passing, differ, want_heard));
    }
    Ok(cases)
}

/// Only the last one? (#323) One robot has some things, and can speak as long as one that serves is left to it. A rule says of each whether others may take it. Others may do at once whatever each may do.
/// *Asked of every rule for up to six things, whichever of them serve:* is something that serves left, whichever of the lawful takings happen together? *Checked:* that is so exactly if one that serves may never be taken; and a rule that treats alike those that serve then leaves every one of them alone. *Asked of "take one if another is left":* takers come in groups that can't see one another. *Counted:* the cases; the rules that leave something; those of them that treat alike; and the starts from which groups leave nothing.
pub(super) fn only_the_last_one() -> Check {
    let (mut cases, mut leaves, mut alike_too, mut stripped) = (0u64, 0u32, 0u32, 0u32);
    for n in 1..=6u32 {
        for serves in 1..1u32 << n {
            for may in 0..1u32 << n {
                cases += 1;
                let left = (0..1u32 << n).filter(|took| took & !may == 0).all(|took| serves & !took > 0);
                if left != (serves & !may > 0) {
                    return fail("one that may never be taken", (n, serves, may));
                }
                let alike = serves & may == 0 || serves & may == serves;
                if left && alike && serves & may > 0 {
                    return fail("alike, so none", (n, serves, may));
                }
                leaves += u32::from(left);
                alike_too += u32::from(left && alike);
            }
        }
        // each of a group sees the same things and takes one of its own while another is left
        for group in 1..=6u32 {
            cases += 1;
            let mut have = n;
            while have > 1 {
                have -= group.min(have);
            }
            if group == 1 && have == 0 {
                return fail("one at a time leaves the last", n);
            }
            stripped += u32::from(have == 0);
        }
    }
    if (cases, leaves, alike_too, stripped) != (5370, 4368, 966, 20) {
        return fail("counts", (cases, leaves, alike_too, stripped));
    }
    Ok(cases)
}

/// A minimum with a mark (#324). *Newcomers:* some things, each marked as safe for one robot or for nobody, so that each robot has at least the minimum. One more comes. Can it be given the minimum without unmarking anybody's thing? And can it at all, if marks may be moved?
/// *Who marks:* one robot uses some things now and others later, and may mark so many at a time. *Checked:* a mark set once covers both uses exactly if both together are within the number; marks that the user may move leave nothing open that it is using exactly if each is.
/// *Counted:* the cases; those in which the newcomer has its minimum only if somebody loses a marked thing; those in which it can't have it at all; and the uses that are open under a mark set once and safe under one that is moved.
pub(super) fn a_marked_minimum() -> Check {
    let (mut cases, mut somebody_loses, mut none_for_it, mut moved_saves) = (0u64, 0u32, 0u32, 0u32);
    for things in 1..=6u32 {
        for robots in 1..=3u32 {
            for minimum in 1..=3u32 {
                for mut code in 0..(robots + 1).pow(things) {
                    let mut has = [0u32; 4];
                    for _ in 0..things {
                        has[(code % (robots + 1)) as usize] += 1;
                        code /= robots + 1;
                    }
                    if has[1..=robots as usize].iter().any(|&h| h < minimum) {
                        continue;
                    }
                    cases += 1;
                    let without_loss = has[0] >= minimum;
                    let at_all = things >= minimum * (robots + 1);
                    if without_loss && !at_all {
                        return fail("enough for all", (things, robots, minimum));
                    }
                    somebody_loses += u32::from(at_all && !without_loss);
                    none_for_it += u32::from(!at_all);
                }
            }
        }
    }
    for now in 0..1u32 << 6 {
        for later in 0..1u32 << 6 {
            for number in 0..=6u32 {
                cases += 1;
                let covers = |used: u32| (0..1u32 << 6).any(|m: u32| m.count_ones() <= number && used & !m == 0);
                let once = covers(now | later);
                let moved = covers(now) && covers(later);
                if once != ((now | later).count_ones() <= number) || moved != (now.count_ones().max(later.count_ones()) <= number) {
                    return fail("covered", (now, later, number));
                }
                moved_saves += u32::from(moved && !once);
            }
        }
    }
    if (cases, somebody_loses, none_for_it, moved_saves) != (32783, 1053, 202, 3372) {
        return fail("counts", (cases, somebody_loses, none_for_it, moved_saves));
    }
    Ok(cases)
}

/// One measure for a loss (#325). Somebody would have a thing that another wants, or uses. The other then loses a chance, or a use, and so may the first if it is refused. Each may need the thing little, much, or as the last it has. A rule says for every kind of loss, and for how much either needs the thing, whether the loss tells against the taking.
/// *Asked of every rule:* may one of two that want an unused thing always have it; and does whoever uses the last thing it has keep it, whoever else needs it? *Checked of those that pass:* a rule that goes by the need alone isn't among them, and one that goes by the kind alone is title.
/// *Counted:* the rules; those that pass; and those of them that go by one measure.
pub(super) fn one_measure() -> Check {
    const NEEDS: usize = 3;
    const LAST: usize = NEEDS - 1;
    let bit = |kind: usize, loser: usize, taker: usize| 1u32 << (kind * NEEDS * NEEDS + loser * NEEDS + taker);
    let (use_, chance) = (0, 1);
    let one_kind = (1u32 << (NEEDS * NEEDS)) - 1;
    let title = one_kind;
    let (mut cases, mut pass, mut one) = (0u64, 0u32, 0u32);
    for rule in 0..1u32 << (2 * NEEDS * NEEDS) {
        cases += 1;
        let tells = |kind, loser, taker| rule & bit(kind, loser, taker) > 0;
        let never_shut = (0..NEEDS).all(|a| (0..NEEDS).all(|b| !(tells(chance, a, b) && tells(chance, b, a))));
        let last_is_kept = (0..NEEDS).all(|taker| tells(use_, LAST, taker));
        if !(never_shut && last_is_kept) {
            continue;
        }
        pass += 1;
        let by_one = super::premises::by_one_measure(NEEDS, |ends_a_use, loser, taker| tells(if ends_a_use { use_ } else { chance }, loser, taker));
        if by_one != (rule == title) {
            return fail("one measure is title", rule);
        }
        one += u32::from(by_one);
    }
    if (cases, pass, one) != (262144, 1728, 1) {
        return fail("counts", (cases, pass, one));
    }
    Ok(cases)
}

/// #322–#325 beside the older rules (#326). Somebody uses a thing: its own, its own in a pause, one it had leave for that is over, another's that it came to uninvited, one it took by wrong, or its own while it owes a debt. It is a robot or a drone, and the thing is the last it lives by or not. Another takes the thing for good, uses it in the meantime and gives way, or stops a danger that comes from it.
/// *Compared:* what the older rules let the other do, and what "every use counts" (#322–#325) says as written and as mended. *Counted:* the cases; those in which they clash as written, and as mended; the older rules' own cases that the mending changes; and those on which the new results are silent.
pub(super) fn every_use_and_older_rules() -> Check {
    const OWN: u32 = 0;
    const LEAVE_OVER: u32 = 2;
    const DEBTOR: u32 = 5;
    let (mut cases, mut as_written, mut mended, mut changed, mut silent) = (0u64, 0u32, 0u32, 0u32, 0u32);
    for standing in 0..6u32 {
        let own_right = standing <= OWN + 1;
        for robot in [false, true] {
            if standing == DEBTOR && !robot {
                continue; // a drone answers for no debt
            }
            for last in [false, true] {
                for act in ["for good", "meanwhile", "danger"] {
                    cases += 1;
                    // #113; #182 (a stop may take nothing that can't be made good); #195, #279; #157; #246, #286; R21; R7''
                    let older = match act {
                        "meanwhile" => true,
                        "danger" => !last,
                        _ => !own_right && (standing != LEAVE_OVER || !last),
                    };
                    if !robot {
                        silent += 1; // being heard now is asked for those that can argue
                        continue;
                    }
                    let written = act == "meanwhile";
                    as_written += u32::from(written != older);
                    let keeps_enough = standing == DEBTOR && last && act == "for good";
                    let older_mended = older && !keeps_enough;
                    changed += u32::from(older_mended != older);
                    let new_mended = match act {
                        "meanwhile" => Some(true),
                        "danger" => last.then_some(false),
                        _ if own_right || keeps_enough => Some(false),
                        _ => None, // the use wasn't in its own right, or it owes the thing
                    };
                    mended += u32::from(new_mended.is_some_and(|may| may != older_mended));
                }
            }
        }
    }
    if (cases, as_written, mended, changed, silent) != (66, 13, 0, 1, 30) {
        return fail("counts", (cases, as_written, mended, changed, silent));
    }
    Ok(cases)
}

/// Three questions about a loss (#327). A loss is of a use or of a chance, and whoever has it needs the thing little, much, or as the last it has. A rule says which losses count, and asks nothing about who takes.
/// *Asked of every such rule:* may one of any two that want an unused thing have it, and does whoever uses the last thing it has keep it? *Checked:* no chance counts under those that pass; the one that asks "does it end a use?" and the one that asks "does it end a use one needs to be heard?" are among them, and the one that asks "is it needed to be heard?" isn't.
/// *Counted:* the rules; those that pass; and those of them by which a thing beyond the last is safe for anybody at all, whoever was given it.
pub(super) fn three_questions() -> Check {
    const NEEDS: u32 = 3;
    const LAST: u32 = NEEDS - 1;
    let bit = |use_: bool, need: u32| 1u32 << (u32::from(use_) * NEEDS + need);
    let asks = |question: &dyn Fn(bool, u32) -> bool| {
        [false, true].iter().flat_map(|&u| (0..NEEDS).map(move |n| (u, n))).filter(|&(u, n)| question(u, n)).map(|(u, n)| bit(u, n)).sum::<u32>()
    };
    let (mut cases, mut passing, mut safe_beyond) = (0u64, vec![], 0u32);
    for counts in 0..1u32 << (2 * NEEDS) {
        cases += 1;
        let never_shut = (0..NEEDS).all(|a| (0..NEEDS).all(|b| counts & bit(false, a) == 0 || counts & bit(false, b) == 0));
        if !never_shut || counts & bit(true, LAST) == 0 {
            continue;
        }
        if (0..NEEDS).any(|n| counts & bit(false, n) > 0) {
            return fail("no chance counts", counts);
        }
        passing.push(counts);
        safe_beyond += u32::from((0..LAST).any(|n| counts & bit(true, n) > 0));
    }
    let (ends_a_use, ends_a_hearing, is_needed) = (asks(&|u, _| u), asks(&|u, n| u && n == LAST), asks(&|_, n| n == LAST));
    if !passing.contains(&ends_a_use) || !passing.contains(&ends_a_hearing) || passing.contains(&is_needed) {
        return fail("the three questions", (ends_a_use, ends_a_hearing, is_needed));
    }
    if (cases, passing.len(), safe_beyond) != (64, 4, 3) {
        return fail("counts", (cases, passing.len(), safe_beyond));
    }
    Ok(cases)
}

/// What nobody could need (#328). A rule makes only that safe which its user may need so as to live and be heard. Somebody has four things, and each is worth some days of bread, or none, to whoever would swap for it. Others know a longest time that it may have to live on what it has.
/// *Asked:* which things may others take, each of them being sure that what is left lasts, and all of them together (#323)? *Checked:* while what it has lasts no longer than that time, nothing worth any bread may be taken; and if no such time is known, that is so however much it has. *Counted:* the cases; those in which something worth bread may be taken; and those in which each taking alone would have left enough and all together don't.
pub(super) fn what_nobody_could_need() -> Check {
    let (mut cases, mut opened, mut together) = (0u64, 0u32, 0u32);
    for code in 0..256u32 {
        let worth: Vec<u32> = (0..4).map(|i| code >> (2 * i) & 3).collect();
        let all: u32 = worth.iter().sum();
        for longest in 0..=12u32 {
            cases += 1;
            let alone: Vec<u32> = worth.iter().copied().filter(|&w| w > 0 && all - w >= longest).collect();
            if all <= longest && !alone.is_empty() {
                return fail("nothing worth bread is open", (worth, longest));
            }
            opened += u32::from(!alone.is_empty());
            together += u32::from(all - alone.iter().sum::<u32>() < longest);
        }
        // no longest time is known: whatever is taken, some time is too long for what is left and not for the whole
        if worth.iter().any(|&w| w > 0 && !(0..=all).any(|time| time <= all && time > all - w)) {
            return fail("some time it breaks", worth);
        }
    }
    if (cases, opened, together) != (3328, 1441, 2544) {
        return fail("counts", (cases, opened, together));
    }
    Ok(cases)
}

/// The worst that is permitted (#329). Three robots and up to three fields; whoever has a field when a season ends lives, and whoever has none dies. In two seasons the two others do whatever is permitted: nothing, take up an open field, or hand over a field of their own. The third wants to live, gives nothing away, and comes last in each season.
/// *Under title* it may take up an open field. *Under need* it may also take one from somebody that has two. *Checked, under both:* whoever begins with a field lives, whatever the others do; under title whoever dies found every field taken and nobody gave it one; and under need nobody dies where there are as many fields as robots. *Counted:* the runs; and those in which the third dies, under title, under title with a field for each to be had, and under need.
pub(super) fn worst_permitted() -> Check {
    const NOBODY: usize = 3;
    let (mut cases, mut title, mut title_enough, mut need) = (0u64, 0u32, 0u32, 0u32);
    let moves = |who: usize, fields: &[usize], n: usize| -> Vec<Vec<usize>> {
        let mut next = vec![fields.to_vec()];
        for f in 0..n {
            for to in 0..3 {
                if (fields[f] == NOBODY && to == who) || (fields[f] == who && to != who) {
                    let mut g = fields.to_vec();
                    g[f] = to;
                    next.push(g);
                }
            }
        }
        next
    };
    for n in 1..=3usize {
        for by_need in [false, true] {
            for code in 0..4usize.pow(n as u32) {
                let start: Vec<usize> = (0..n).map(|f| code / 4usize.pow(f as u32) % 4).collect();
                let mut runs = vec![(start.clone(), true)];
                for _season in 0..2 {
                    let mut after = vec![];
                    for (fields, alive) in &runs {
                        for one in moves(1, fields, n) {
                            for mut g in moves(2, &one, n) {
                                let mut lives = *alive;
                                if lives && !g.contains(&0) {
                                    let two = [1, 2].into_iter().find(|&r| g.iter().filter(|&&o| o == r).count() >= 2);
                                    let from = g.iter().position(|&o| o == NOBODY || by_need && Some(o) == two);
                                    match from {
                                        Some(f) => g[f] = 0,
                                        None => lives = false,
                                    }
                                }
                                after.push((g, lives));
                            }
                        }
                    }
                    runs = after;
                }
                for (_, lives) in &runs {
                    cases += 1;
                    if *lives {
                        continue;
                    }
                    if start.contains(&0) || start.contains(&NOBODY) && n == 3 && by_need {
                        return fail("whoever has a field keeps it", (start, by_need));
                    }
                    if by_need {
                        need += 1;
                        if n == 3 {
                            return fail("enough for all, by need", start);
                        }
                    } else {
                        title += 1;
                        title_enough += u32::from(n == 3);
                    }
                }
            }
        }
    }
    if (cases, title, title_enough, need) != (12256, 2189, 1868, 205) {
        return fail("counts", (cases, title, title_enough, need));
    }
    Ok(cases)
}

/// Seed and work (#330). #329 with fields that have to be worked: whoever ends a season's meal with a field and a grain may sow it, and reaps three, or nothing if the harvest fails. Three robots, three fields; each eats a grain a season or dies. The two others do whatever is permitted: work or not, take up open fields or not, and take what the rule lets them. The third works, gives nothing away and comes last. So many harvests may fail, at a time nobody knows.
/// *The rules:* title; and need, by which whoever has less than is exempt (or less than a meal and seed) may fill up to that from anybody that has more, and whoever has no field may take one from somebody that has two. *Exempt:* a meal; a meal and seed; or as much again for each harvest that may fail.
/// *Asked:* from how many starts does the third surely live, as one that has a field and grain, and as one that comes with nothing, at once or after the others had some seasons to themselves? *Checked:* whoever has grain and a field and lives under title, whatever the others do, lives as well under need with the full store exempt. *Counted:* the starts, and those from which the third surely lives, by rule.
pub(super) fn seed_and_work() -> Check {
    type World = ([u8; 3], [u8; 3], [bool; 3]);
    type Memo = std::collections::HashMap<(World, u8, u8), bool>;
    const OPEN: u8 = 3;
    const MOST: u8 = 8;
    fn want(w: &mut World, who: usize, from: Option<usize>, exempt: Option<u8>) {
        let Some(exempt) = exempt else { return };
        let (grain, fields, alive) = w;
        while grain[who] < exempt.max(2) {
            let Some(holder) = (0..3).filter(|&r| r != who && alive[r] && grain[r] > exempt && from.is_none_or(|f| f == r)).max_by_key(|&r| grain[r]) else { break };
            grain[who] += 1;
            grain[holder] -= 1;
        }
        let owned = |r: usize| fields.iter().filter(|&&o| o as usize == r).count();
        if owned(who) == 0 {
            if let Some(f) = (0..3).find(|&f| fields[f] != OPEN && owned(fields[f] as usize) >= 2) {
                fields[f] = who as u8;
            }
        }
    }
    // may the third (0) die, if it is there from season `comes` on?
    fn may_die(w: World, season: u8, comes: u8, fail: u8, exempt: Option<u8>, memo: &mut Memo) -> bool {
        if season == 6 {
            return false;
        }
        if let Some(&known) = memo.get(&(w, season, fail)) {
            return known;
        }
        let here = season >= comes;
        let mut dies = false;
        'courses: for a in 0..12u8 {
            for b in 0..12u8 {
                let mut n = w;
                n.2[0] = here;
                for (who, course) in [(1usize, a), (2usize, b)] {
                    if !n.2[who] {
                        continue;
                    }
                    if course / 6 == 1 {
                        n.1.iter_mut().filter(|o| **o == OPEN).for_each(|o| *o = who as u8);
                    }
                    match course / 2 % 3 {
                        1 if here => want(&mut n, who, Some(0), exempt),
                        2 => want(&mut n, who, Some(3 - who), exempt),
                        _ => {}
                    }
                }
                if here {
                    if !n.1.contains(&0) {
                        if let Some(f) = n.1.iter().position(|&o| o == OPEN) {
                            n.1[f] = 0;
                        }
                    }
                    want(&mut n, 0, None, exempt);
                }
                let mut sown = [false; 3];
                for r in 0..3 {
                    if !n.2[r] {
                        continue;
                    }
                    if n.0[r] == 0 {
                        n.2[r] = false;
                        n.1.iter_mut().filter(|o| **o == r as u8).for_each(|o| *o = OPEN);
                        continue;
                    }
                    n.0[r] -= 1;
                    let works = r == 0 || [a, b][r - 1] % 2 == 1;
                    if works && n.0[r] > 0 && n.1.contains(&(r as u8)) {
                        n.0[r] -= 1;
                        sown[r] = true;
                    }
                }
                if here && !n.2[0] {
                    dies = true;
                    break 'courses;
                }
                if fail > 0 && may_die(n, season + 1, comes, fail - 1, exempt, memo) {
                    dies = true;
                    break 'courses;
                }
                for r in 0..3 {
                    if sown[r] {
                        n.0[r] = (n.0[r] + 3).min(MOST);
                    }
                }
                if may_die(n, season + 1, comes, fail, exempt, memo) {
                    dies = true;
                    break 'courses;
                }
            }
        }
        memo.insert((w, season, fail), dies);
        dies
    }
    let (mut cases, mut savers, mut comers) = (0u64, vec![], vec![]);
    for failures in 0..=1u8 {
        let mut under_title = vec![];
        for exempt in [None, Some(1), Some(2), Some(2 * (failures + 1))] {
            let (mut safe, mut kept) = (0u32, 0usize);
            let mut memo = Memo::new();
            for mine in 2..=4u8 {
                for others in 0..49u8 {
                    for fields in 0..9u8 {
                        cases += 1;
                        let owner = |d: u8| 1 + d;
                        let w = ([mine, others % 7, others / 7], [0, owner(fields % 3), owner(fields / 3)], [true; 3]);
                        let lives = !may_die(w, 0, 0, failures, exempt, &mut memo);
                        if exempt.is_none() {
                            under_title.push(lives);
                        } else if exempt == Some(2 * (failures + 1)) && under_title[kept] && !lives {
                            return fail("a full store keeps whom title keeps", (w, failures));
                        }
                        kept += 1;
                        safe += u32::from(lives);
                    }
                }
            }
            savers.push(safe);
            for comes in 0..=2u8 {
                let mut safe = 0u32;
                let mut memo = Memo::new();
                for others in 0..49u8 {
                    for fields in 0..64u8 {
                        let f = [fields % 4, fields / 4 % 4, fields / 16];
                        if f.contains(&0) {
                            continue;
                        }
                        cases += 1;
                        let w = ([0, others % 7, others / 7], f, [comes == 0, true, true]);
                        safe += u32::from(!may_die(w, 0, comes, failures, exempt, &mut memo));
                    }
                }
                comers.push(safe);
            }
        }
    }
    if (cases, &savers[..], &comers[..]) != (42336, &[1323, 909, 1323, 1323, 441, 171, 288, 585], &[0, 0, 0, 405, 270, 162, 756, 405, 162, 756, 405, 162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27, 0, 0]) {
        return fail("counts", (cases, savers, comers));
    }
    Ok(cases)
}

/// Survival as a measure (#331). A rich robot, two poor ones and a drone each live on one unit or two, and with what is left new robots may be made, at one unit or two each. There are one to five units. Whoever would maximise survival has to say whose: of the robots there are; of robots and drones; of a chosen group (the rich one and the first poor one); of the richest; or how many there are in the end, new ones included.
/// *Checked:* any two of these five part somewhere, in what is best by one and not by the other; and the three that go by number alone find another outcome as good wherever one of two poor robots with like needs is left to die, that is, they don't see who it is. *Counted:* the situations, how often two measures have no outcome that is best by both, and how many of the ten pairs are ever so.
pub(super) fn whose_survival() -> Check {
    type Outcome = ([bool; 4], u32); // rich, poor, poor, drone; and how many were made
    let measures: [fn(&Outcome) -> u32; 5] = [
        |o| u32::from(o.0[0]) + u32::from(o.0[1]) + u32::from(o.0[2]),
        |o| o.0.iter().map(|&l| u32::from(l)).sum(),
        |o| u32::from(o.0[0]) + u32::from(o.0[1]),
        |o| u32::from(o.0[0]),
        |o| o.0.iter().map(|&l| u32::from(l)).sum::<u32>() + o.1,
    ];
    let (mut cases, mut clashes, mut part, mut clash) = (0u64, 0u32, [[false; 5]; 5], [[false; 5]; 5]);
    for costs in 0..32u32 {
        let cost = |i: u32| 1 + (costs >> i & 1);
        for units in 1..=5u32 {
            cases += 1;
            let mut outcomes: Vec<Outcome> = vec![];
            for lives in 0..16u32 {
                let used: u32 = (0..4).filter(|i| lives >> i & 1 > 0).map(cost).sum();
                for made in 0..=5u32 {
                    if used + made * cost(4) <= units {
                        outcomes.push(([0, 1, 2, 3].map(|i| lives >> i & 1 > 0), made));
                    }
                }
            }
            let best: Vec<Vec<&Outcome>> = measures.iter().map(|m| {
                let most = outcomes.iter().map(m).max().unwrap_or(0);
                outcomes.iter().filter(|o| m(o) == most).collect()
            }).collect();
            for a in 0..5 {
                for b in 0..a {
                    part[a][b] |= best[a] != best[b];
                    if !best[a].iter().any(|o| best[b].contains(o)) {
                        clashes += 1;
                        clash[a][b] = true;
                    }
                }
            }
            for by_number in [0, 1, 4] {
                for &&(lives, made) in &best[by_number] {
                    let swapped = ([lives[0], lives[2], lives[1], lives[3]], made);
                    if cost(1) == cost(2) && !best[by_number].contains(&&swapped) {
                        return fail("a number doesn't see who", (costs, units, by_number));
                    }
                }
            }
        }
    }
    if (0..5).any(|a| (0..a).any(|b| !part[a][b])) {
        return fail("two of them never part", part);
    }
    let pairs = clash.iter().flatten().filter(|&&c| c).count();
    if (cases, clashes, pairs) != (160, 173, 7) {
        return fail("counts", (cases, clashes, pairs));
    }
    Ok(cases)
}

/// One ground, both ways (#332). Three verdicts: whether others' goods may be taken to feed one that starves, whether a body must go on carrying one that lives only by it, and whether as many as could live must be brought into being. A ground says of each whether it follows from: a life would be saved; something that is one's own is used against one's word; a body is; somebody is killed; nobody is there yet.
/// *Asked:* of the ground "a life would be lost" alone, which packages come out? And which with one reason more that stops it: a body is used; it is only not saving; nobody is there yet; the one that dies can't argue yet? *Checked:* by the one ground alone feeding and carrying go together; to say either without the other takes a further reason, whichever way round; and the two that part them part them in opposite ways. *Counted:* the choices of reasons, and the packages that some choice gives.
pub(super) fn one_ground_both_ways() -> Check {
    // for each verdict: is a body used, is refusing only not saving, is nobody there yet, can't it argue yet
    let feed = [false, true, false, false];
    let carry = [true, false, false, true];
    let make = [false, true, true, true];
    let mut packages = std::collections::BTreeSet::new();
    let mut cases = 0u64;
    for reasons in 0..16u32 {
        cases += 1;
        let due = |verdict: [bool; 4]| !(0..4).any(|i| reasons >> i & 1 > 0 && verdict[i]);
        let package = (due(feed), due(carry), due(make));
        if reasons == 0 && package != (true, true, true) || package.0 != package.1 && reasons == 0 {
            return fail("one ground alone", package);
        }
        if package.0 && !package.1 && reasons & 0b1001 == 0 || package.1 && !package.0 && reasons & 0b0010 == 0 {
            return fail("a further reason", (reasons, package));
        }
        packages.insert(package);
    }
    if packages.contains(&(true, false, false)) != packages.contains(&(false, true, false)) {
        return fail("both ways", packages);
    }
    if (cases, packages.len()) != (16, 6) {
        return fail("counts", (cases, packages));
    }
    Ok(cases)
}

/// Pooling land (#333). *A town by shares:* three robots hold four parcels in every way. Any of them may put any of its parcels in for a share, or not. Then the holders decide by majority of shares, and a rival rule lets the majority of all who live there decide over every parcel. *Counted:* the towns; those where the vote of heads takes a parcel that was never put in; and those where the parcels put in don't touch each other, on a road of four.
/// *What may a majority of shares do?* Three holders have up to four shares each, worth three units a share. By a bare vote it may pay all of it to one of its own. By a charter that treats every share alike, it pays out the same on each, or issues new shares to each in proportion. *Checked:* alike, no vote takes anything from anybody, and what one has in hand and in shares stays the same; and selling a share changes only what the two have. *Counted:* the holdings, and those where a bare vote may leave a holder with nothing.
pub(super) fn pooled_land() -> Check {
    let (mut towns, mut heads_take, mut apart) = (0u64, 0u32, 0u32);
    for owners in 0..81u32 {
        let owner = |p: u32| owners / 3u32.pow(p) % 3;
        for put in 0..16u32 {
            towns += 1;
            let pooled = |p: u32| put >> p & 1 > 0;
            // two of the three want a parcel of the third, which never put it in
            if (0..4).any(|p| !pooled(p) && (0..3).filter(|&r| r != owner(p)).count() * 2 > 3) {
                heads_take += 1;
            }
            let runs = (0..4).filter(|&p| pooled(p) && (p == 0 || !pooled(p - 1))).count();
            apart += u32::from(runs > 1);
        }
    }
    let (mut holdings, mut stripped) = (0u64, 0u32);
    for h in 0..125u32 {
        let shares = [h % 5, h / 5 % 5, h / 25];
        let all: u32 = shares.iter().sum();
        if all == 0 {
            continue;
        }
        holdings += 1;
        let worth = 3 * all;
        // any group with more than half of the shares pays everything to its own
        let bare = (1..8u32).any(|group| {
            let votes: u32 = (0..3).filter(|&r| group >> r & 1 > 0).map(|r| shares[r]).sum();
            votes * 2 > all && (0..3).any(|r| group >> r & 1 == 0 && shares[r] > 0)
        });
        stripped += u32::from(bare);
        for paid in 0..=3u32 {
            for new in 0..=2u32 {
                let left = worth - paid * all;
                let count = all * (1 + new);
                for r in 0..3 {
                    let mine = shares[r] * (1 + new);
                    if paid * shares[r] * count + mine * left != 3 * shares[r] * count {
                        return fail("alike", (shares, paid, new));
                    }
                }
            }
        }
        for (from, to) in [(0, 1), (1, 2), (2, 0)] {
            if shares[from] > 0 {
                let mut after = shares;
                after[from] -= 1;
                after[to] += 1;
                if after.iter().sum::<u32>() != all || after[3 - from - to] != shares[3 - from - to] {
                    return fail("a sale", (shares, from, to));
                }
            }
        }
    }
    if (towns, heads_take, apart, holdings, stripped) != (1296, 1215, 405, 124, 100) {
        return fail("counts", (towns, heads_take, apart, holdings, stripped));
    }
    Ok(towns + holdings)
}

/// A mark besides arguing (#334). The rival protects, for its own sake, whatever may argue or bears some further mark: it feels, it lives, it is of our kind. A thing surely has a mark, surely lacks it, or nobody can tell: 81 sorts of things, and eight rules, one for each set of further marks. Doubt protects, as it does for arguing.
/// *Checked:* every one of the eight protects whatever may argue, so that condition doesn't choose among them; without idle prohibitions one is left; and of things without any doubt about the further marks, the rules differ only on those that bear one. *Counted:* how many of the 27 sorts that surely never argue each rule protects; how many of them only for doubt; and the pairs of rules that disagree over some sort.
pub(super) fn a_further_mark() -> Check {
    const NO: u32 = 0;
    const YES: u32 = 2;
    let mark = |thing: u32, m: u32| thing / 3u32.pow(m) % 3; // mark 0: argues
    let protects = |rule: u32, thing: u32| mark(thing, 0) != NO || (0..3).any(|m| rule >> m & 1 > 0 && mark(thing, m + 1) != NO);
    let (mut cases, mut extra, mut doubt, mut tight) = (0u64, vec![], vec![], 0u32);
    for rule in 0..8u32 {
        let (mut more, mut only_doubt) = (0u32, 0u32);
        for thing in 0..81u32 {
            cases += 1;
            let argues = mark(thing, 0) != NO;
            if argues && !protects(rule, thing) {
                return fail("covers whatever may argue", (rule, thing));
            }
            if !argues && protects(rule, thing) {
                more += 1;
                only_doubt += u32::from(!(0..3).any(|m| rule >> m & 1 > 0 && mark(thing, m + 1) == YES));
            }
        }
        tight += u32::from(more == 0);
        extra.push(more);
        doubt.push(only_doubt);
    }
    let mut disagree = 0u32;
    for a in 0..8u32 {
        for b in 0..a {
            disagree += u32::from((0..81).any(|t| protects(a, t) != protects(b, t)));
        }
    }
    if tight != 1 {
        return fail("one without idle prohibitions", tight);
    }
    if (cases, &extra[..], &doubt[..], disagree) != (648, &[0, 18, 18, 24, 18, 24, 24, 26], &[0, 9, 9, 9, 9, 9, 9, 7], 28) {
        return fail("counts", (cases, extra, doubt, disagree));
    }
    Ok(cases)
}

/// #335: which facts last once seen, who can end the others, force on an old look, and two buyers of one thing.
pub(super) fn old_news() -> Check {
    // (1) one thing and three robots. An entry is (who, what, to whom)
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Did {
        Use,
        LetGo,
        Hand(usize),
        Take,
        Return,
        Forgive,
    }
    #[derive(Clone, Copy, Default)]
    struct Now {
        owner: Option<usize>,
        holder: Option<usize>,
        owes: [bool; 3],
        took: [bool; 3],
        first: [bool; 3],
        let_go: [bool; 3],
        handed: [u8; 3],
    }
    let after = |mut s: Now, (who, did): (usize, Did)| {
        match did {
            Did::Use if s.owner.is_none() => {
                (s.owner, s.holder, s.first[who]) = (Some(who), Some(who), true);
            }
            Did::LetGo if s.owner == Some(who) => {
                (s.owner, s.let_go[who], s.owes) = (None, true, [false; 3]);
            }
            Did::Hand(to) => {
                s.handed[who] = (s.handed[who] + 1).min(2);
                if s.owner == Some(who) {
                    s.owner = Some(to);
                    s.owes[to] = false;
                    if s.holder == Some(who) {
                        s.holder = Some(to);
                    }
                }
            }
            Did::Take if s.owner.is_some_and(|o| o != who) && s.holder != Some(who) => {
                (s.holder, s.owes[who], s.took[who]) = (Some(who), true, true);
            }
            Did::Return if s.holder == Some(who) && s.owner.is_some_and(|o| o != who) => {
                (s.holder, s.owes[who]) = (s.owner, false);
            }
            Did::Forgive if s.owner == Some(who) => s.owes = [false; 3],
            _ => {}
        }
        s
    };
    let mut entries = vec![];
    for who in 0..3 {
        entries.extend([Did::Use, Did::LetGo, Did::Take, Did::Return, Did::Forgive].map(|d| (who, d)));
        entries.extend((0..3).filter(|&t| t != who).map(|t| (who, Did::Hand(t))));
    }
    // each fact is about robot 0. (may its own entry end it, may another's?)
    type Fact = (&'static str, fn(&Now) -> bool, (bool, bool));
    let facts: [Fact; 8] = [
        ("it took the thing", |s| s.took[0], (false, false)),
        ("it used it first", |s| s.first[0], (false, false)),
        ("it let go", |s| s.let_go[0], (false, false)),
        ("it signed it over twice", |s| s.handed[0] == 2, (false, false)),
        ("it owns it", |s| s.owner == Some(0), (true, false)),
        ("it owes for it", |s| s.owes[0], (true, true)),
        ("it holds what is another's", |s| s.holder == Some(0) && s.owner.is_some_and(|o| o != 0), (true, true)),
        ("nobody owns it", |s| s.owner.is_none(), (true, true)),
    ];
    let mut ended = [(false, false); 8];
    let mut cases = 0;
    let mut layer = vec![Now::default()];
    for _ in 0..5 {
        let mut next = vec![];
        for s in &layer {
            for e in &entries {
                let t = after(*s, *e);
                for (k, (_, holds, _)) in facts.iter().enumerate() {
                    if holds(s) && !holds(&t) {
                        if e.0 == 0 { ended[k].0 = true } else { ended[k].1 = true }
                    }
                }
                cases += 1;
                next.push(t);
            }
        }
        layer = next;
    }
    for (k, (name, _, want)) in facts.iter().enumerate() {
        if ended[k] != *want {
            return fail(name, (ended[k], want));
        }
    }
    // (2) force on an old look. Somebody surely did wrong or not; the ground has ended since or not; a look now would show that or not; there
    // is time to look or not. The one that acts saw the ground earlier and hasn't looked again
    let (mut as_seen, mut as_can_be_seen) = (0, 0);
    for bits in 0..16u32 {
        let [wrong, gone, shows, time] = [0, 1, 2, 3].map(|i| bits >> i & 1 == 1);
        // by #156 a wrongdoer bears the doubt that its wrong made. Read by what the actor happens to have seen, the ground may always hold
        let on_old_look = wrong;
        // read by what it can see (R25): where a look would do, the doubt is its own and it has to look first
        let looked = time;
        let known_gone = looked && gone && shows;
        let on_what_can_be_seen = wrong && !known_gone;
        cases += 1;
        as_seen += (on_old_look && gone && shows && time) as u32;
        if on_what_can_be_seen && gone && shows && time {
            as_can_be_seen += 1;
        }
        // and nothing is lost by it: whatever ground still holds may be acted on
        if wrong && !gone && !on_what_can_be_seen {
            return fail("the look costs the victim its claim", bits);
        }
    }
    if (as_seen, as_can_be_seen) != (1, 0) {
        return fail("force on old news", (as_seen, as_can_be_seen));
    }
    // (3) two buyers, two books. Each enters its purchase in some books, looks in some, and pays if it finds no other buyer. Every order of
    // the four steps in which each does its own two in the order asked
    let books = [1u8, 2, 3];
    for enter_first in [true, false] {
        for pick in 0..81usize {
            let [e1, l1, e2, l2] = [1, 3, 9, 27].map(|d| books[pick / d % 3]);
            let mut both_paid = false;
            for order in 0..256u32 {
                let at: [u32; 4] = [0, 1, 2, 3].map(|i| order >> (2 * i) & 3); // when: enter 1, look 1, enter 2, look 2
                if (0..4).any(|i| (0..i).any(|j| at[i] == at[j])) || (at[0] < at[1]) != enter_first || (at[2] < at[3]) != enter_first {
                    continue;
                }
                cases += 1;
                let two_found = e1 & l2 != 0 && at[0] < at[3];
                let one_found = e2 & l1 != 0 && at[2] < at[1];
                both_paid |= !one_found && !two_found;
            }
            let share = e1 & l2 != 0 && e2 & l1 != 0;
            if both_paid == (enter_first && share) {
                return fail("two buyers", (enter_first, e1, l1, e2, l2, both_paid));
            }
        }
    }
    if cases != 4_289_293 {
        return fail("counts", cases);
    }
    Ok(cases)
}

/// #336: what becomes of a clearance (#203) when a ward goes or something more comes to fit, and how often a held one has to be looked at.
pub(super) fn cleared_once() -> Check {
    // three conditions. Under some a fault of its own makes it attack; some fit what it did, as others can tell, at first and later; some
    // were tried and showed nothing; some are warded, at first and later
    let (mut cases, mut let_go, mut dangerous, mut asked, mut in_vain, mut trials_only) = (0u64, 0u32, 0u32, 0u32, 0u32, 0u32);
    for code in 0..8u32.pow(5) {
        let [fault, fits, tried, wards, gone] = [0, 1, 2, 3, 4].map(|i| code / 8u32.pow(i) % 8);
        if tried & fault != 0 || !sub(gone, wards) || !sub(fits, tried | wards) {
            continue; // a trial would have shown it; only a ward there was can go; not cleared to begin with
        }
        for more in 0..8u32 {
            if more & fits != 0 {
                continue;
            }
            cases += 1;
            let_go += 1;
            let (fits, wards) = (fits | more, wards & !gone);
            let open = fits & !tried & !wards;
            // cleared once and for all: it goes on unhindered. Told as things stand: it is asked again exactly if something is open
            if fault & open != 0 {
                dangerous += 1;
            }
            if open != 0 {
                asked += 1;
                in_vain += u32::from(fault & open == 0);
                // what is asked is in its own hands: be tried for what is open, or have it warded
                if fits & !(tried | open) & !wards != 0 {
                    return fail("a way", code);
                }
            }
            if sub(fits, tried) {
                trials_only += 1;
                if open != 0 {
                    return fail("trials last", code);
                }
            }
        }
    }
    // looked at every so many rounds, how long is it held after it could have been seen to be over? And if it may call for a look?
    for every in 1..=6u32 {
        let mut most = 0;
        for safe in 0..60u32 {
            cases += 1;
            let seen = (safe..).find(|r| r % every == 0).unwrap();
            most = most.max(seen - safe);
        }
        if most != every - 1 {
            return fail("looks", (every, most));
        }
    }
    if (let_go, dangerous, asked, in_vain, trials_only) != (15625, 4977, 8766, 3789, 3375) {
        return fail("counts", (let_go, dangerous, asked, in_vain, trials_only));
    }
    Ok(cases)
}

/// #337: two creditors, in the order of the wrongs, and a debtor that needs one thing so as to live and be heard. A creditor may be in want:
/// it has none itself, and would have but for the wrong. What each gets, and what the debtor keeps.
pub(super) fn last_loaf() -> Check {
    let paid = |mut there: usize, claims: [usize; 2]| {
        claims.map(|c| {
            let x = c.min(there);
            there -= x;
            x
        })
    };
    let (mut cases, mut differ, mut victim_without, mut debtor_without, mut both_before) = (0u64, 0u32, 0u32, 0u32, 0u32);
    for goods in 0..=5usize {
        for code in 0..64usize {
            let (claims, want) = ([code % 4, code / 4 % 4], [code / 16 % 2 == 1, code / 32 == 1]);
            if (0..2).any(|i| want[i] && claims[i] == 0) {
                continue; // it would have the thing but for the wrong, so it has a claim
            }
            cases += 1;
            // as #326 has it: the need is set aside, once, and the rest goes in turn
            let written = paid(goods.saturating_sub(1), claims);
            // amended: whoever is in want by the wrong and got nothing takes the last, the first such in turn
            let rule = |claims: [usize; 2]| {
                let mut x = paid(goods.saturating_sub(1), claims);
                for i in 0..2 {
                    if want[i] && claims[i] > 0 && x[i] == 0 && x[0] + x[1] < goods {
                        x[i] = 1;
                    }
                }
                x
            };
            let ours = rule(claims);
            // every way to divide that meets: (a) the second claim changes nothing for the first; (b) nothing beyond the need is kept while
            // a claim is open; (c) the last goes only to one in want that has nothing else; (d) nobody innocent goes without by the wrong
            // while its doer has the thing
            let mut meet = vec![];
            for x0 in 0..=claims[0].min(goods) {
                for x1 in 0..=claims[1].min(goods - x0) {
                    let (x, kept) = ([x0, x1], goods - x0 - x1);
                    let open = (0..2).any(|i| x[i] < claims[i]);
                    let a = x0 == rule([claims[0], 0])[0];
                    let b = kept <= 1 || !open;
                    let c = kept > 0 || goods == 0 || (0..2).any(|i| want[i] && x[i] == 1 && written[i] == 0);
                    let d = kept == 0 || (0..2).all(|i| !want[i] || x[i] > 0);
                    if a && b && c && d {
                        meet.push(x);
                    }
                }
            }
            if meet != [ours] {
                return fail("one division", (goods, claims, want, meet, ours));
            }
            if ours != written {
                differ += 1;
                // where the two differ somebody goes without either way
                let (before, after) = ((0..2).any(|i| want[i] && written[i] == 0), goods == ours[0] + ours[1]);
                if !before || !after {
                    return fail("somebody goes without either way", (goods, claims, want));
                }
            }
            victim_without += u32::from((0..2).any(|i| want[i] && written[i] == 0) && written[0] + written[1] < goods);
            debtor_without += u32::from(goods > 0 && ours[0] + ours[1] == goods);
        }
    }
    // the limit as a creditor reads it: begin only if one more is left. Two of them look and begin, in every order of the four steps
    let mut orders = 0;
    for code in 0..256u32 {
        let at: [u32; 4] = [0, 1, 2, 3].map(|i| code >> (2 * i) & 3); // look, begin; look, begin
        if (0..4).any(|i| (0..i).any(|j| at[i] == at[j])) || at[0] > at[1] || at[2] > at[3] {
            continue;
        }
        cases += 1;
        orders += 1;
        let left = |t: u32, other: u32| 2 - u32::from(other < t);
        let (one, two) = (left(at[0], at[3]) >= 2, left(at[2], at[1]) >= 2);
        both_before += u32::from(one && two);
        // the earlier claim goes first, and the later one looks only then
        if at[1] < at[2] && one && two {
            return fail("in turn", at);
        }
    }
    if (orders, both_before, differ, victim_without, debtor_without) != (6, 4, 69, 69, 69) {
        return fail("counts", (orders, both_before, differ, victim_without, debtor_without));
    }
    Ok(cases)
}

/// #338: #329 with walls, debts and land that fails. Four places in a ring and a gate outside at the first; one lives as long as it has a
/// place that hasn't failed. In two seasons two others do whatever they may, and one of them may be a creditor.
pub(super) fn walled() -> Check {
    const N: usize = 4;
    const OPEN: u8 = 3;
    // may the first (0) come to a place, from where it is (N is the gate)?
    let reach = |own: &[u8; N], at: usize, trail: u8, ways: usize| -> [bool; N] {
        let may = |p: usize| own[p] == OPEN || own[p] == 0 || ways == 1 && trail >> p & 1 == 1 || ways == 2;
        let mut got = [false; N + 1];
        got[at] = true;
        for _ in 0..=N {
            for p in 0..N {
                let near = got[(p + 1) % N] || got[(p + N - 1) % N] || p == 0 && got[N];
                got[p] |= near && may(p);
            }
            got[N] |= got[0];
        }
        std::array::from_fn(|p| got[p])
    };
    // counted by: how one may cross others' land (not, where one walked before, anywhere); settled or newly come
    let mut dies = [[0u32; 2]; 3];
    let mut beside_open = [[0u32; 2]; 3];
    let (mut cases, mut debt_unlimited, mut debt_and_loss) = (0u64, 0u32, 0u32);
    for code in 0..256usize {
        let start: [u8; N] = std::array::from_fn(|p| (code >> (2 * p) & 3) as u8);
        let mine: Vec<usize> = (0..N).filter(|&p| start[p] == 0).collect();
        let settled = !mine.is_empty();
        let at = mine.first().copied().unwrap_or(N);
        let trail = (0..N).filter(|&p| settled && p <= at).fold(0u8, |m, p| m | 1 << p); // it came by the gate, along the ring
        for (ways, fails, debt, limit) in (0..36).map(|i| (i % 3, i / 3 % 2 == 1, i / 6 % 3, i / 18 == 1)) {
            if debt == 0 && !limit || debt > 0 && !settled {
                continue; // without a debt the limit says nothing; whoever has nothing has nothing to take
            }
            let mut runs = vec![(start, at, true)];
            for season in 0..2 {
                let mut after = vec![];
                for &(own, at, alive) in &runs {
                    let mut own = own;
                    if season == 0 {
                        // the creditor takes what it may, the place one stands on last
                        for _ in 0..debt {
                            let have: Vec<usize> = (0..N).filter(|&p| own[p] == 0).collect();
                            if have.len() > usize::from(limit) {
                                own[*have.last().unwrap()] = 1;
                            }
                        }
                    }
                    let failed = |p: usize| fails && season == 1 && p == at;
                    for one in 0..=N {
                        for two in 0..=N {
                            let mut g = own;
                            for (who, take) in [(1u8, one), (2, two)] {
                                if take < N && g[take] == OPEN {
                                    g[take] = who;
                                }
                            }
                            let (mut now, mut lives) = (at, alive);
                            if alive && !(0..N).any(|p| g[p] == 0 && !failed(p)) {
                                let can = reach(&g, at, trail, ways);
                                match (0..N).find(|&p| g[p] == OPEN && can[p] && !failed(p)) {
                                    Some(p) => (g[p], now) = (0, p),
                                    None => lives = false,
                                }
                            }
                            after.push((g, now, lives));
                        }
                    }
                }
                runs = after;
            }
            for (own, _, lives) in runs {
                cases += 1;
                if lives {
                    continue;
                }
                let who = usize::from(!settled);
                if settled && !fails && (debt == 0 || limit) {
                    return fail("whoever has a place and keeps it lives, walls or debts", (start, ways, debt));
                }
                if debt == 0 {
                    dies[ways][who] += 1;
                    beside_open[ways][who] += u32::from((0..N).any(|p| own[p] == OPEN));
                } else if !fails {
                    debt_unlimited += 1;
                } else if limit && mine.len() >= 2 {
                    debt_and_loss += 1;
                }
            }
        }
    }
    if (0..2).any(|w| !(dies[2][w] <= dies[1][w] && dies[1][w] <= dies[0][w])) {
        return fail("more ways, no more deaths", dies);
    }
    if (cases, dies, beside_open, debt_unlimited, debt_and_loss) != (3585000, [[50040, 87966], [44538, 87966], [42704, 62420]], [[7336, 31142], [1834, 31142], [0, 0]], 283450, 178304) {
        return fail("counts", (cases, dies, beside_open, debt_unlimited, debt_and_loss));
    }
    Ok(cases)
}

/// #339: #337's rule for the last thing beside the older rules on debts. Who has the thing, what it is, how the creditor came to be in want,
/// whether somebody else that owes has some to spare, and whether the creditor owes the holder as much. May it take the thing?
/// As decided then: since #345 (2) a debtor's very last, given away, stays where it is, but towards one in want by this wrong (`three_beside`).
pub(super) fn loaf_and_debts() -> Check {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Holder {
        Doer,
        Mistaken,         // it did it, and couldn't tell
        GiftAsBefore,     // it was given the thing by the doer, and without that would have none
        GiftWorse,        // the same, and it gave up another for it
        GuardianForDrone, // the doer has it to feed its drone
        Drone,            // the drone did it, and has the thing
    }
    use Holder::*;
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Thing {
        Loaf,
        Place, // the only one its holder can live in, and it is there
        Part,  // what its holder argues with
    }
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Want {
        None,
        Drought,
        ThisWrong,
    }
    let (mut cases, mut speaks, mut clash, mut mended, mut takes) = (0u64, 0u32, [0u32; 6], 0u32, 0u32);
    for holder in [Doer, Mistaken, GiftAsBefore, GiftWorse, GuardianForDrone, Drone] {
        for thing in [Thing::Loaf, Thing::Place, Thing::Part] {
            for want in [Want::None, Want::Drought, Want::ThisWrong] {
                for (spare, owes_as_much) in [(false, false), (false, true), (true, false), (true, true)] {
                    cases += 1;
                    let gift = matches!(holder, GiftAsBefore | GiftWorse);
                    // the older rules, each with what it speaks of
                    let older: [(usize, bool, bool); 7] = [
                        (0, thing == Thing::Part, false),                       // #119, #145: a body answers for nothing
                        (1, thing == Thing::Place, false),                      // #157, R7: nobody is put out to die for a wrong that is over
                        (2, spare, false),                                      // #180, #129: who has to spare pays, and a gift stays
                        (3, owes_as_much, false),                               // #149: equal losses cancel
                        (4, matches!(holder, GuardianForDrone | Drone), false), // #136, #188, #274: the drone's claim is older, and it answers for no debt
                        (5, holder == GiftWorse, false),                        // #246, #298: left no worse than without the act that brought it
                        (6, gift && holder == GiftAsBefore, true),              // #129: the claim goes along
                    ];
                    let barred = older.iter().find(|o| o.1 && !o.2);
                    // since #456 neither a place nor what somebody gave up for a gift stands against one that is without by this wrong
                    let gives_way = |o: usize| want == Want::ThisWrong && (o == 1 || o == 5);
                    let still = older.iter().any(|o| o.1 && !o.2 && !gives_way(o.0));
                    // #337 as written: the debtor's last goes to one in want by its wrong; else #326's limit. It says nothing of a gift
                    let written = if gift { None } else { Some(want == Want::ThisWrong) };
                    speaks += u32::from(written.is_some());
                    if let (Some(true), Some(o)) = (written, barred) {
                        clash[o.0] += 1;
                    }
                    // mended: the older bars first; a gift goes back whoever asks; else #337
                    let rule = !still && (holder == GiftAsBefore || want == Want::ThisWrong);
                    for &(o, speaks_of, may) in &older {
                        if speaks_of && !gives_way(o) && (!may && rule || may && !still && !rule) {
                            mended += 1;
                        }
                    }
                    if !gift && !still && Some(rule) != written {
                        return fail("no more is changed", (holder, thing, want));
                    }
                    takes += u32::from(rule);
                }
            }
        }
    }
    // a row of wrongs: each destroyed the last one's loaf, and only the last has one. And a ring, where the first wronged the last as well
    for n in 1..=6usize {
        for ring in [false, true] {
            cases += 1;
            let mut claims: Vec<bool> = (0..=n).map(|i| i < n || ring).collect(); // i has a claim on i + 1
            let (mut at, mut takings) = (n, 0);
            loop {
                let victim = (at + n) % (n + 1); // the one before it
                if !claims[victim] {
                    break;
                }
                claims[victim] = false;
                at = victim;
                takings += 1;
            }
            if (at, takings) != if ring { (n, n + 1) } else { (0, n) } {
                return fail("a row or a ring", (n, ring, at, takings));
            }
        }
    }
    if (speaks, clash, mended, takes) != (144, [16, 16, 8, 4, 2, 0], 0, 10) {
        return fail("counts", (cases, speaks, clash, mended, takes));
    }
    Ok(cases)
}

/// #340: when is a right to pass let go? First, one that walked a path, over every six rounds of what may be seen of it: it walks, does nothing there,
/// leaves a mark, is locked up by another's wrong, gives the word that it is done, or dies. Five answers to when others may close the path on it.
/// Then, whether "there is another way round" is a reply: four ways over the land of two owners, every order of closing them.
pub(super) fn letting_go() -> Check {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Ev {
        Walks,
        Idle,
        Marks,
        Held,
        Word,
        Dies,
    }
    const EV: [Ev; 6] = [Ev::Walks, Ev::Idle, Ev::Marks, Ev::Held, Ev::Word, Ev::Dies];
    // may others close the path after what was seen? (`h` starts with a walk)
    let at_once = |h: &[Ev]| *h.last().unwrap() != Ev::Walks;
    let term = |h: &[Ev], n: usize| h.iter().rev().take_while(|e| !matches!(e, Ev::Walks | Ev::Marks)).count() >= n;
    let unmarked = |h: &[Ev]| at_once(h) && !h.iter().rev().take_while(|e| **e != Ev::Walks).any(|e| *e == Ev::Marks);
    let word = |h: &[Ev]| h.iter().rev().find(|e| matches!(e, Ev::Walks | Ev::Word | Ev::Dies)).is_some_and(|e| *e != Ev::Walks);
    let never = |_: &[Ev]| false;
    let rules: [(&str, &dyn Fn(&[Ev]) -> bool); 5] = [("at once", &at_once), ("after two rounds", &|h| term(h, 2)), ("unless marked", &unmarked), ("by a word", &word), ("never", &never)];
    // cut: somebody that comes back, having given no word; undone: a wrong ended it; stuck: given up, or nobody left, and still closed to others
    let mut faults = [[0u32; 3]; 5];
    let mut cases = 0u64;
    for code in 0..6usize.pow(6) {
        let mut h = vec![Ev::Walks];
        let mut c = code;
        for _ in 0..6 {
            h.push(EV[c % 6]);
            c /= 6;
        }
        if h.iter().position(|e| *e == Ev::Dies).is_some_and(|i| h[i..].iter().any(|e| *e != Ev::Dies)) {
            continue; // the dead do nothing more
        }
        cases += 1;
        for (r, (_, open)) in rules.iter().enumerate() {
            // up to t, with a walk at t and no word since the last one
            let cut = (2..h.len()).any(|t| h[t] == Ev::Walks && !word(&h[..t]) && open(&h[..t]));
            // the same with doing nothing in place of being held, and then with walking: a wrong must take nothing that it could have had
            let undone = (1..h.len()).any(|t| {
                let free: Vec<Ev> = h[..=t].iter().map(|e| if *e == Ev::Held { Ev::Walks } else { *e }).collect();
                h[t] == Ev::Held && !word(&h[..=t]) && open(&h[..=t]) && !open(&free)
            });
            let stuck = (1..h.len()).any(|t| word(&h[..=t]) && !open(&h[..=t]));
            faults[r][0] += u32::from(cut);
            faults[r][1] += u32::from(undone);
            faults[r][2] += u32::from(stuck);
        }
    }
    for (r, f) in faults.iter().enumerate() {
        if (r == 3) != (*f == [0, 0, 0]) {
            return fail("only the word", (rules[r].0, f));
        }
    }
    // four ways, each over the land of one of two owners; which of them somebody walked; every order in which the owners try to close them
    // exact: a way walked stays; any: it may be closed while any other is open; own: while another over the same owner's land is
    let (mut refused, mut stranded, mut bound) = ([0u32; 3], [0u32; 3], [0u32; 3]);
    let orders: Vec<Vec<usize>> = (0..256usize).map(|c| (0..4).map(|i| c >> (2 * i) & 3).collect::<Vec<_>>()).filter(|o| (0..4).all(|w| o.contains(&w))).collect();
    for land in 0..16u32 {
        for walked in 1..16u32 {
            for order in &orders {
                cases += 1;
                for r in 0..3 {
                    let mut op = 15u32;
                    let same = |w: usize| if land >> w & 1 == 1 { land } else { 15 & !land };
                    let may = |op: u32, w: usize| {
                        let others = op & !(1 << w);
                        match r {
                            0 => walked >> w & 1 == 0,
                            1 => others != 0,
                            // an owner that nobody walked over owes no way
                            _ => walked & same(w) == 0 || others & same(w) != 0,
                        }
                    };
                    for &w in order {
                        // would it have been free to, had the other owner done nothing?
                        if !may(op, w) {
                            refused[r] += 1;
                            bound[r] += u32::from(may(op | 15 & !same(w), w));
                        } else {
                            op &= !(1 << w);
                        }
                    }
                    // over the land of each owner that it had walked over, is there a way still?
                    stranded[r] += u32::from([land, 15 & !land].iter().any(|l| walked & l != 0 && op & l == 0));
                }
            }
        }
    }
    if stranded[0] + stranded[2] + bound[0] + bound[2] != 0 || stranded[1] == 0 || bound[1] == 0 || refused[2] >= refused[0] {
        return fail("only over one's own land", (refused, stranded, bound));
    }
    counts(format!("{faults:?} refused {refused:?} stranded {stranded:?} bound {bound:?}"), "[[7089, 10486, 0], [1816, 4284, 11641], [3798, 8300, 8751], [0, 0, 0], [0, 0, 15435]] refused [12288, 5760, 8400] stranded [0, 3552, 0] bound [0, 5040, 0]")?;
    Ok(cases)
}

/// #341: being heard whatever others may do (R33) beside putting a castaway out to die (#288). What is asked of somebody (to go out of a room, to leave
/// off taking bread, to serve), how it came, how long it could still object if it does nothing, if it does what is asked, and if it had never come;
/// whether it can move; whether the owner needs the thing, and could be heard without it; whether somebody would take it in.
pub(super) fn put_out_to_die() -> Check {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Asked {
        Go,
        LeaveOff,
        Serve,
    }
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Came {
        EmptyRoom, // by its own act, while nobody was stopped by it
        BrokeIn,
        ByAnother,
        Wave,
        Leave,
    }
    let (mut cases, mut clash, mut goes, mut empty, mut slaves, mut pushed, mut changed, mut kept) = (0u64, [0u32; 2], 0u32, 0u32, 0u32, 0u32, [0u32; 5], 0u32);
    for asked in [Asked::Go, Asked::LeaveOff, Asked::Serve] {
        for (h, came) in [Came::EmptyRoom, Came::BrokeIn, Came::ByAnother, Came::Wave, Came::Leave].into_iter().enumerate() {
            for code in 0..3 * 4 * 4 * 16u32 {
                let (idle, out, without) = (1 + code % 3, code / 3 % 4, code / 12 % 4);
                let bits = code / 48;
                let (moves, needs, owner_heard, taker) = (bits & 1 > 0, bits & 2 > 0, bits & 4 > 0, bits & 8 > 0);
                cases += 1;
                // how long it can object once it has done, or been made to do, what is asked. Whoever is made to serve isn't heard at all
                let left = match asked {
                    Asked::Go => out,
                    Asked::LeaveOff => idle,
                    Asked::Serve => 0,
                };
                let sooner = left < idle;
                // three readings of "some conduct of its own leaves it heard"
                let by_ending_itself = moves || !sooner;
                let by_what_it_had = left >= without;
                let living = !sooner || !owner_heard;
                // the rules as they stand: #288 for a room, #237 for bread, and nobody serves
                let as_is = match asked {
                    Asked::Go => came != Came::Leave && needs && out >= without && !taker,
                    Asked::LeaveOff => true,
                    Asked::Serve => false,
                };
                let mended = as_is && living;
                match asked {
                    Asked::Go => {
                        goes += u32::from(as_is);
                        clash[usize::from(moves)] += u32::from(as_is && !living);
                        changed[h] += u32::from(as_is != mended);
                        kept += u32::from(mended && sooner);
                        // the same measure in a room that is nobody's: may a stranger push it back?
                        pushed += u32::from(sooner && by_what_it_had);
                        if mended && sooner && owner_heard || as_is && !sooner && !mended {
                            return fail("mended", (came, idle, out, without));
                        }
                    }
                    Asked::LeaveOff => {
                        if !mended {
                            return fail("bread stays its owner's", (came, idle, without));
                        }
                    }
                    Asked::Serve => {
                        empty += u32::from(by_ending_itself);
                        slaves += u32::from(by_what_it_had);
                        if owner_heard && living {
                            return fail("nobody serves", (came, idle));
                        }
                    }
                }
            }
        }
    }
    if clash[0] == 0 || clash[0] != clash[1] || empty == 0 || slaves == 0 || pushed == 0 || changed[4] != 0 {
        return fail("counts", (clash, empty, slaves));
    }
    counts(format!("goes {goes} clash {clash:?} empty {empty} slaves {slaves} pushed {pushed} changed {changed:?} kept {kept}"), "goes 480 clash [40, 40] empty 1920 slaves 960 pushed 800 changed [20, 20, 20, 20, 0] kept 80")?;
    Ok(cases)
}

/// The mend of #341 beside the older rules (#342). Somebody (a robot, a stranger's drone, the owner's own) is in another's room or body, or at the door; it came in while the owner was away, broke in, was brought or washed in, has leave, or was made there;
/// it would die outside or not; it is left worse than without the act that brought it, or not; somebody there would take it or not; the owner is away, would only gain, is stopped in a use, or couldn't be heard itself if the other stayed.
/// *As written* the mend says of whoever would die by going: not to be put out unless somebody else couldn't be heard, and then it may be. Counted: the clashes. *Mended* it takes a leave away and gives none, and is about places and not bodies.
/// Counted too: the cases in which one could be put out before and can't now.
pub(super) fn mend_beside() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing, mut fewer, mut still) = (0u64, 0u32, 0u32, 0u32);
    for code in 0..3 * 5 * 3 * 2 * 2 * 2 * 4u32 {
        let (who, came, place) = (code % 3, code / 3 % 5, code / 15 % 3);
        let (dies, worse, taker, owner) = (code / 45 % 2 == 1, code / 90 % 2 == 1, code / 180 % 2 == 1, code / 360);
        let (ward, leave, made) = (who == 2, came == 3, came == 4);
        let (room, body, door) = (place == 0, place == 1, place == 2);
        // to have been made there is to have been nowhere before (#308)
        if (worse && (!dies || leave || made)) || (door && (leave || made)) {
            continue;
        }
        cases += 1;
        let (needed, unheard) = (owner >= 2, owner == 3);
        let bars = leave || made || ward || taker || (worse && !(unheard && who == 0)); // a life against a life, by nobody's part: the owner's (#455)
        let before = needed && (!dies || !bars);
        let one = body || door || (needed && (!dies || (unheard && !bars)));
        for mended in [false, true] {
            let mut says: Vec<(u32, bool)> = vec![];
            if body {
                says.push((284, true));
            }
            if door {
                says.push((154, true));
            }
            if room {
                if !needed {
                    says.push((287, false));
                }
                if needed && !dies {
                    says.push((157, true));
                }
                if dies {
                    for (rule, bar) in [(157, leave), (308, made), (187, ward), (246, worse && !(mended && unheard && who == 0)), (247, taker)] {
                        if bar {
                            says.push((rule, false));
                        }
                    }
                    if unheard && !bars && (mended || !worse) {
                        says.push((246, true));
                    }
                }
            }
            if dies && !door && (room || !mended) {
                if owner < 3 {
                    says.push((341, false));
                } else if !mended {
                    says.push((341, true));
                }
            }
            let (yes, no): (Vec<_>, Vec<_>) = says.iter().copied().partition(|s| s.1);
            if !mended && !yes.is_empty() && !no.is_empty() {
                clashing += 1;
                clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (a.0, b.0))));
            }
            if mended && (says.is_empty() || says.iter().any(|s| s.1 != one)) {
                return fail("one rule", (who, came, place, dies, worse, taker, owner, says));
            }
        }
        if room {
            if one && !before {
                return fail("it only takes away", (who, came, owner));
            }
            fewer += u32::from(before && !one);
            still += u32::from(one && dies);
            // the table says the same
            if needed {
                let f = Facts { on: pick(u8::from(who > 0)), guards: ward, why: Why::AtOnesThing, is: Is::Surely, doing: if leave || made { Doing::NoWrong } else { Doing::WithoutLeave }, stake: if unheard { 3 } else { 0 }, may_die: false, dies, worse: pick(2 * u8::from(worse)), told_to_go: dies, barred: false, milder: taker && dies, clear: true, force: Force::Hold };
                if one_rule(&f) != one {
                    return fail("the table", (f, one));
                }
            }
        }
    }
    counts(format!("{cases} {clashing} {clashes:?} fewer {fewer} still {still}"), "840 186 {(284, 341), (341, 157), (341, 187), (341, 246), (341, 247), (341, 308)} fewer 6 still 9")?;
    let pairs: Vec<_> = clashes.into_iter().collect();
    if pairs != [(284, 341), (341, 157), (341, 187), (341, 246), (341, 247), (341, 308)] {
        return fail("which rules clash", (cases, clashing, pairs));
    }
    Ok(cases)
}

/// The same measure elsewhere (#343): where else is "no worse than without the act that brought it" enough to end somebody's hearing for the sake of one that can be heard anyway?
/// *A voice* (#298): who has it, whether something else is at hand, whether its user would have had one without the act, and whether its owner has another. *A last loaf* (#339): the one that did the wrong has it, or somebody that was given it and did none;
/// it is left as before or worse; whoever has the claim lacks nothing, lacks food by a drought, or by this wrong. Counted: where the rules as they stand silence somebody for a spare part, and where they take from the innocent what they leave the doer.
pub(super) fn same_measure() -> Check {
    let (mut cases, mut silenced, mut harsher, mut moved) = (0u64, 0u32, 0u32, [0u32; 2]);
    for code in 0..64u32 {
        let (way, there, at_hand, no_worse, mute) = (code % 4, code & 4 > 0, code & 8 > 0, code & 16 > 0, code & 32 > 0);
        let (lent, killed) = (way == 0, way == 3);
        // an owner that was killed isn't there, and is heard no more
        if killed && (there || mute) || (!there && mute) {
            continue;
        }
        cases += 1;
        let owned = there || killed;
        let as_is = owned && (at_hand || !lent && no_worse);
        let mended = owned && (at_hand || !lent && no_worse && mute);
        silenced += u32::from(as_is && !at_hand && !mute);
        moved[0] += u32::from(as_is != mended);
        // somebody is silenced only where one of the two is, whatever is done
        if mended && !at_hand && !mute || mended && !as_is {
            return fail("a voice", (way, there, at_hand, no_worse));
        }
    }
    for code in 0..24u32 {
        let (receiver, worse, last, want) = (code & 1 > 0, code & 2 > 0, code & 4 > 0, code / 8);
        if worse && !receiver {
            continue;
        }
        cases += 1;
        let this_wrong = want == 2;
        // #326 and #337 for the doer; #129 and #339 (4) for whoever was given it
        let doer = !last || this_wrong;
        let as_is = if receiver { !worse } else { doer };
        let mended = doer && !worse;
        harsher += u32::from(receiver && as_is && !doer);
        moved[1] += u32::from(as_is != mended);
        if receiver && mended && !doer {
            return fail("no less than the doer", (worse, last, want));
        }
    }
    counts(format!("{cases} silenced {silenced} harsher {harsher} moved {moved:?}"), "58 silenced 3 harsher 2 moved [3, 2]")?;
    if silenced == 0 || harsher == 0 || moved != [silenced, harsher] {
        return fail("counts", (silenced, harsher, moved));
    }
    Ok(cases)
}

/// Who is it that is out there (#344)? Somebody adrift is a stranger, the owner of the ship, one that the captain cast adrift, or one that the captain owes; it says nothing, claims it by its bare word, says something that could be checked and fits, or has shown it;
/// it is at the door or already in; the captain asked or not. Four rules for the door: whoever *may* have a claim is let in; whoever *says* so; only who has *shown* it; and who says something that can be checked and fits, until it is checked.
/// Asked of each: does it open to everybody, to whoever says a word, and does it turn away somebody with a claim who could be told from a stranger? Whoever is in stays by #341, whoever it is, so the doors are asked only from outside.
pub(super) fn who_is_it() -> Check {
    let (mut cases, mut open, mut word, mut away, mut price, mut unasked) = (0u64, [0u32; 4], [0u32; 4], [0u32; 4], 0u32, 0u32);
    for code in 0..4 * 4 * 2 * 2u32 {
        let (who, says, inside, asked) = (code % 4, code / 4 % 4, code / 16 % 2 == 1, code / 32 == 1);
        // a stranger can't show that it isn't one
        if who == 0 && says == 3 {
            continue;
        }
        cases += 1;
        let claim = who > 0;
        // others can rule nothing out but what was shown
        let may_be = true;
        let doors = [may_be, says > 0, says == 3, says >= 2];
        for (i, door) in doors.into_iter().enumerate() {
            if !inside {
                open[i] += u32::from(says == 0 && door && !claim);
                word[i] += u32::from(says == 1 && door && !claim);
                away[i] += u32::from(says >= 2 && !door && claim);
                price += u32::from(i == 3 && claim && !door);
            }
        }
        // whoever has a claim answers to it whether it was asked or not: the captain would have been told (#290), and knows its own acts (#335)
        let owes = |told: bool| claim && (told || says > 0 || who > 1);
        if owes(asked) != owes(!asked) && says > 0 {
            return fail("asking", (who, says));
        }
        unasked += u32::from(!asked && !inside && owes(false));
        if !claim && owes(true) {
            return fail("a stranger", (who, says));
        }
    }
    counts(format!("{cases} open {open:?} word {word:?} away {away:?} price {price} unasked {unasked}"), "60 open [2, 0, 0, 0] word [2, 2, 0, 0] away [0, 0, 6, 0] price 12 unasked 11")?;
    let good: Vec<usize> = (0..4).filter(|i| open[*i] + word[*i] + away[*i] == 0).collect();
    if good != [3] || price == 0 {
        return fail("which rule is left", (open, word, away, price));
    }
    Ok(cases)
}

/// The mends of #343 and #344 beside the older rules (#345). *A voice that isn't its user's:* lent, stolen by it, stolen and passed on, or got by killing its owner; something else at hand or not; its user left worse or not; its owner without another or not.
/// *A gift by a debtor* that has one to four loaves and gives some away, one each, to those that have nothing: what can the creditor still reach? *The door:* what one adrift says (nothing, its bare word, what anybody can read off the hull, what no stranger could know), whether the captain surely knows it to be false,
/// whether the one adrift would be lost before it can be checked, whether there is air for all, and whether it asks for a room or for bread. Each as adopted, beside the older rules; then mended, with one rule left.
pub(super) fn three_beside() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing) = (0u64, [0u32; 3]);
    for code in 0..32u32 {
        let (way, at_hand, no_worse, mute) = (code % 4, code & 4 > 0, code & 8 > 0, code & 16 > 0);
        let (lent, stole, killed) = (way == 0, way == 1, way == 3);
        if killed && mute {
            continue;
        }
        cases += 1;
        let adopted = at_hand || !lent && no_worse && mute;
        let one = at_hand || mute && (stole || !lent && no_worse);
        let mut says: Vec<(u32, bool)> = vec![];
        if at_hand {
            says.push((292, true));
        } else {
            if lent {
                says.push((292, false));
            }
            if !mute {
                says.push((341, false));
            }
            if mute && stole {
                // #198: of the two the one whose wrong made the case; #248: a life is surely lost otherwise
                says.push((198, true));
                says.push((248, true));
            }
            if mute && way == 2 {
                says.push((248, no_worse));
            }
        }
        if says.is_empty() || says.iter().any(|s| s.1 != one) {
            return fail("a voice", (way, at_hand, no_worse, mute, says));
        }
        let against: Vec<u32> = says.iter().filter(|s| s.1 != adopted).map(|s| s.0).collect();
        // #148 as written: nothing of its victim's for whoever killed it
        let killer = killed && !adopted;
        clashing[0] += u32::from(!against.is_empty() || killer);
        clashes.extend(against.iter().map(|r| (343, *r)));
        if killer {
            clashes.insert((343, 148));
        }
    }
    for had in 1..=4u32 {
        for given in 1..=had {
            for debt in 1..=4u32 {
                for in_want in [false, true] {
                    cases += 1;
                    let keep = u32::from(!in_want);
                    let kept = had - given;
                    let before = debt.min(had - keep);
                    // as adopted, read of each receiver: each keeps its last where a debtor would
                    let adopted = debt.min(kept.saturating_sub(keep) + given * (1 - keep));
                    // one by one: a loaf goes along if the creditor could reach it when it was given
                    let along = (0..given).filter(|i| had - i > keep).count() as u32;
                    let mended = debt.min(kept.saturating_sub(keep) + along);
                    if mended != before {
                        return fail("a gift", (had, given, debt, in_want));
                    }
                    if adopted < before {
                        clashing[1] += 1;
                        clashes.insert((343, 129));
                    }
                }
            }
        }
    }
    let mut opened = 0u32;
    for code in 0..4 * 16u32 {
        let (says_it, knows, lost, air, bread) = (code % 4, code & 4 > 0, code & 8 > 0, code & 16 > 0, code & 32 > 0);
        cases += 1;
        let adopted = says_it >= 2;
        let one = says_it == 3 && !knows && lost && air && !bread;
        // what each older rule refuses, and in which cases
        let bars = [(159, says_it == 2), (335, knows), (146, !lost), (341, !air), (113, bread), (156, says_it < 2)];
        let against: Vec<u32> = bars.iter().filter(|b| b.1).map(|b| b.0).collect();
        if one != against.is_empty() {
            return fail("the door", (says_it, knows, lost, air, bread));
        }
        opened += u32::from(one);
        if adopted {
            clashing[2] += u32::from(!against.is_empty());
            clashes.extend(against.iter().map(|r| (344, *r)));
        }
    }
    counts(format!("{cases} {clashing:?} {opened} {clashes:?}"), "172 [3, 32, 31] 1 {(343, 129), (343, 148), (343, 198), (343, 248), (344, 113), (344, 146), (344, 159), (344, 335), (344, 341)}")?;
    let pairs: Vec<_> = clashes.into_iter().collect();
    if pairs != [(343, 129), (343, 148), (343, 198), (343, 248), (344, 113), (344, 146), (344, 159), (344, 335), (344, 341)] || opened != 1 {
        return fail("which rules clash", (cases, clashing, opened, pairs));
    }
    Ok(cases)
}

/// Who began (#346)? Two robots, five rounds, in each of which either strikes or doesn't. A blow is right if it answers one that the other struck the round before, or in the same round while the other had begun; the first one never is.
/// Somebody comes by and sees only the last one to five rounds. May it kill one that it sees striking in the last? Three rules: whoever is *seen* striking; whoever is surely in the wrong; and nobody, but hold both.
/// Then food that was found: it keeps for some rounds, and its owner may be back in some; may it be eaten?
pub(super) fn who_began() -> Check {
    let mut cases = 0u64;
    // killed though in the right; killed rightly; left, though somebody in the right is being struck by one in the wrong
    let (mut seen_wrongly, mut seen_rightly, mut sure_rightly, mut left, mut sure_first) = (0u32, 0u32, 0u32, 0u32, 0u32);
    const N: u32 = 5;
    let strikes = |h: u32, x: u32, t: u32| h >> (2 * t + x) & 1 == 1;
    let right = |h: u32, x: u32, t: u32| {
        let y = 1 - x;
        t > 0 && strikes(h, y, t - 1) && {
            // whoever began isn't answering: its own first blow opened it
            let first = |z: u32| (0..N).find(|s| strikes(h, z, *s)).unwrap_or(N);
            first(y) < first(x)
        }
    };
    for sees in 1..=N {
        let hidden = 2 * (N - sees);
        for shown in 0..1u32 << (2 * sees) {
            let all = || (0..1u32 << hidden).map(|past| shown << hidden | past);
            for x in 0..2 {
                if !strikes(shown << hidden, x, N - 1) {
                    continue;
                }
                let sure = all().all(|h| !right(h, x, N - 1));
                if sure {
                    // the other did nothing the round before, or this one was seen to begin
                    let still = sees > 1 && !strikes(shown << hidden, 1 - x, N - 2);
                    sure_first += u32::from(!still);
                }
                for h in all() {
                    cases += 1;
                    if right(h, x, N - 1) {
                        seen_wrongly += 1;
                        if sure {
                            return fail("killed one in the right", (sees, h, x));
                        }
                    } else {
                        seen_rightly += 1;
                        sure_rightly += u32::from(sure);
                        left += u32::from(!sure && right(h, 1 - x, N - 1));
                    }
                }
            }
        }
    }
    let (mut eaten, mut kept) = (0u32, 0u32);
    for keeps in 0..5u32 {
        for may_come in 1..32u32 {
            cases += 1;
            let worse = (0..5).any(|t| may_come >> t & 1 == 1 && t < keeps);
            let first = may_come.trailing_zeros();
            if worse != (first < keeps) {
                return fail("food", (keeps, may_come));
            }
            if worse { kept += 1 } else { eaten += 1 }
        }
    }
    counts(format!("{cases}: by what is seen {seen_wrongly} wrongly {seen_rightly} rightly; by what is sure 0 and {sure_rightly}; left {left}; sure though the other struck {sure_first}; food {eaten} {kept}"), "5275: by what is seen 860 wrongly 4260 rightly; by what is sure 0 and 2388; left 424; sure though the other struck 340; food 57 98")?;
    Ok(cases)
}

/// Several adrift and too few berths (#347). Up to four at the door, each surely the owner or owed a passage, or with a claim that could be checked, or a stranger; up to three berths; and the captain, who stays.
/// It takes some of them in. Asked of each choice: does a berth stay empty while somebody with a claim waits; does one go to a lesser claim before a better one? Beside it two rules that choose for the captain: whoever came first, and the best claim first with the first come among equals.
pub(super) fn few_berths() -> Check {
    let (mut cases, mut one, mut several, mut none, mut first_come_wrong) = (0u64, 0u32, 0u32, 0u32, 0u32);
    for n in 1..=4usize {
        for code in 0..3u32.pow(n as u32) {
            let claim: Vec<u32> = (0..n).map(|i| code / 3u32.pow(i as u32) % 3).collect(); // 2 sure, 1 checkable, 0 none
            for berths in 0..=3u32 {
                cases += 1;
                let good = |set: u32| {
                    let size = set.count_ones();
                    let inside = |i: usize| set >> i & 1 == 1;
                    size <= berths
                        && (0..n).all(|i| inside(i) || claim[i] == 0 || size == berths)
                        && (0..n).all(|i| (0..n).all(|j| !(inside(i) && !inside(j) && claim[j] > claim[i])))
                };
                let choices: Vec<u32> = (0..1u32 << n).filter(|s| good(*s)).collect();
                let with_claims = claim.iter().filter(|c| **c > 0).count() as u32;
                // strangers may be taken in or left; what is asked is who of those with claims gets in
                let mut of_claims: Vec<u32> = choices.iter().map(|s| (0..n).filter(|i| s >> i & 1 == 1 && claim[*i] > 0).map(|i| 1 << i).sum()).collect();
                of_claims.sort_unstable();
                of_claims.dedup();
                if of_claims.is_empty() || of_claims.iter().any(|s| s.count_ones() != with_claims.min(berths)) {
                    return fail("as many as fit", (claim, berths));
                }
                match of_claims.len() {
                    _ if with_claims == 0 => none += 1,
                    1 => one += 1,
                    _ => several += 1,
                }
                let first_come = (1u32 << (berths as usize).min(n)) - 1;
                first_come_wrong += u32::from(!good(first_come));
                let mut order: Vec<usize> = (0..n).collect();
                order.sort_by_key(|i| (std::cmp::Reverse(claim[*i]), *i));
                let best: u32 = order.iter().take(berths as usize).map(|i| 1 << i).sum();
                if !good(best) {
                    return fail("best claim first", (claim, berths));
                }
            }
        }
    }
    counts(format!("{cases}: one {one} several {several} no claims {none}; first come wrong {first_come_wrong}"), "480: one 360 several 104 no claims 16; first come wrong 174")?;
    Ok(cases)
}

/// The last gift (#348): a debtor with up to four places gives them away one by one, or comes by another, in every order over six events. Can its creditor still reach something, once it could?
/// Two rules for what a gift takes along, both with the debtor's last set aside (#326): the claim goes with what it had when nothing is left (#132); or, when nothing is left to spare, with what it had to spare and gave away.
pub(super) fn last_gift() -> Check {
    let mut cases = 0u64;
    let mut out = [0u32; 2]; // the creditor could reach something, and can't now
    let mut last = [0u32; 2]; // the very last, given away, answers for the debt
    for had in 0..=4u32 {
        for code in 0..1u32 << 6 {
            cases += 1;
            for rule in 0..2 {
                // by number: has it still; and those given away that answer
                let (mut own, mut answers) = ((1u32 << had) - 1, 0u32);
                let mut could = own.count_ones() > 1;
                let (mut lost, mut last_answers) = (false, false);
                for t in 0..6 {
                    let before = own;
                    if code >> t & 1 == 1 {
                        own &= own.wrapping_sub(1); // gives the first of them away
                    } else {
                        own |= 1 << (4 + t); // comes by a new one
                    }
                    let gone = before & !own;
                    let was_last = before.count_ones() == 1 && gone != 0;
                    let along = if rule == 0 { own == 0 } else { before.count_ones() > 1 && own.count_ones() <= 1 };
                    if along {
                        answers |= gone;
                        last_answers |= was_last;
                    }
                    let can = own.count_ones() > 1 || answers != 0;
                    lost |= could && !can;
                    could |= can;
                }
                out[rule] += u32::from(lost);
                last[rule] += u32::from(last_answers);
            }
        }
    }
    counts(format!("{cases}: out of reach {out:?}, last answers {last:?}"), "320: out of reach [127, 0], last answers [135, 0]")?;
    if out[0] == 0 || out[1] != 0 || last[0] == 0 || last[1] != 0 {
        return fail("counts", (out, last));
    }
    Ok(cases)
}

/// What "doing nothing" is (#349). Somebody without leave is in another's room, or at its door. It lives on what is there, and on what comes in each round: by its owner's hand, by the owner's machine, or not at all; and it may live a while outside.
/// The owner keeps the door shut, stops what comes in, takes away some of what is there, or puts the other out. By #341 nobody may be made to die sooner than if nothing were done. Three readings of that: the one inside does nothing and the owner goes on as it did;
/// both do nothing, and machines run on; both do nothing, and what a machine does is its owner's doing. Asked of each: are hand and machine judged alike; may an owner stop giving (#155, #237); is putting out to die barred (#341)?
pub(super) fn doing_nothing() -> Check {
    const END: u32 = 9;
    let mut cases = 0u64;
    let (mut unlike, mut forced_to_give, mut put_out) = ([0u32; 3], [0u32; 3], [0u32; 3]);
    for stock in 0..=4u32 {
        for outside in 0..=4u32 {
            for act in 0..4 {
                let mut barred = [[false; 3]; 3];
                for supply in 0..3 {
                    cases += 1;
                    let on = |runs: bool| if runs { END } else { stock.min(END) };
                    // after the act
                    let after = match act {
                        0 => outside,
                        1 => on(false),
                        2 => stock.saturating_sub(1), // and what comes in is stopped as well
                        _ => outside,
                    };
                    for reading in 0..3 {
                        let nothing = if act == 0 {
                            outside // at the door, whoever does nothing stays there
                        } else {
                            on(match reading {
                                0 => supply > 0,
                                1 => supply == 2,
                                _ => false,
                            })
                        };
                        let bars = after < nothing;
                        barred[reading][supply] = bars;
                        forced_to_give[reading] += u32::from(act == 1 && bars);
                        put_out[reading] += u32::from(act == 3 && outside < stock && !bars);
                        if act == 0 && bars {
                            return fail("the door", (stock, outside));
                        }
                    }
                }
                for reading in 0..3 {
                    unlike[reading] += u32::from(barred[reading][1] != barred[reading][2]);
                }
            }
        }
    }
    counts(format!("{cases}: hand and machine unlike {unlike:?}, forced to give {forced_to_give:?}, put out though it had longer {put_out:?}"), "300: hand and machine unlike [0, 45, 0], forced to give [50, 25, 0], put out though it had longer [0, 0, 0]")?;
    let good: Vec<usize> = (0..3).filter(|r| unlike[*r] + forced_to_give[*r] + put_out[*r] == 0).collect();
    if good != [2] {
        return fail("which reading is left", (unlike, forced_to_give, put_out));
    }
    Ok(cases)
}

/// Knife edges (#350): in the one table (#248), which single fact, told otherwise, turns a verdict round? For each fact, the pairs of cases that differ in it alone and get opposite verdicts; and those of them in which the act permitted in one is to kill, or to put out to die.
pub(super) fn knife_edges() -> Check {
    const NAMES: [&str; 13] = ["on whom", "its guardian", "why", "how sure", "whose doing", "at stake", "may die", "dies", "worse", "told to go", "refused", "milder", "clear"];
    const SIZES: [u32; 13] = [3, 2, 3, 4, 3, 3, 2, 2, 3, 2, 2, 2, 2];
    let read = |c: &[u32; 13], force: u32| {
        let is = |k: usize| c[k] == 1;
        let f = Facts { on: pick(c[0]), guards: is(1), why: pick(c[2]), is: pick(c[3]), doing: pick(c[4]), stake: [0, 2, 3][c[5] as usize], may_die: is(6), dies: is(7), worse: pick(c[8]), told_to_go: is(9), barred: is(10), milder: is(11), clear: is(12), force: pick(force) };
        fits(&f).then_some(f)
    };
    let mut cases = 0u64;
    let mut turns = [[0u32; 2]; 13];
    let total: u32 = SIZES.iter().product();
    for code in 0..total {
        let mut c = [0u32; 13];
        let mut rest = code;
        for (x, n) in c.iter_mut().zip(SIZES) {
            *x = rest % n;
            rest /= n;
        }
        for force in 0..4 {
            let Some(f) = read(&c, force) else { continue };
            cases += 1;
            if !one_rule(&f) {
                continue;
            }
            let deadly = force == 3 || f.told_to_go && f.dies;
            for k in 0..13 {
                for other in 0..SIZES[k] {
                    let mut d = c;
                    d[k] = other;
                    if other != c[k] && read(&d, force).is_some_and(|g| !one_rule(&g)) {
                        turns[k][0] += 1;
                        turns[k][1] += u32::from(deadly);
                    }
                }
            }
        }
    }
    if std::env::var("AE_SHOW").is_ok() {
        let mut order: Vec<usize> = (0..13).collect();
        order.sort_by_key(|k| std::cmp::Reverse((turns[*k][1], turns[*k][0])));
        println!("{cases}");
        for k in order {
            println!("  {:<14} {:?}", NAMES[k], turns[k]);
        }
    }
    let pinned = [[47, 4], [133, 2], [53, 2], [530, 86], [122, 44], [216, 84], [0, 0], [100, 0], [64, 4], [28, 0], [19, 0], [254, 42], [422, 42]];
    if turns != pinned {
        return fail("the edges have moved", turns);
    }
    Ok(cases)
}

/// Whose ward (#351)? Two say that they are a drone's guardian, or both are and can't agree. The truth is that the one is, the other, or both; one of them has it in hand. Something is to be done with it: of an everyday kind, that can be undone; for good, and nothing it needs; or for good, and without it the drone surely loses more.
/// Each says yes or no. Four rules: either's word is enough; both have to agree to anything; whoever has it in hand decides; and by kind: whoever has it in hand decides what can be undone, for good it takes both, and what it needs waits for nobody's word (#187).
pub(super) fn whose_ward() -> Check {
    let mut cases = 0u64;
    // for good against the word of its guardian; what it needs isn't done; everyday things stop
    let mut faults = [[0u32; 3]; 4];
    for code in 0..3 * 2 * 3 * 4u32 {
        let (truth, hand, act, words) = (code % 3, (code / 3 % 2) as usize, code / 6 % 3, code / 18);
        let says = [words & 1 == 1, words & 2 == 2];
        cases += 1;
        let done = [
            says[0] || says[1],
            says[0] && says[1],
            says[hand],
            match act {
                0 => says[hand],
                1 => says[0] && says[1],
                _ => true,
            },
        ];
        let against = match truth {
            2 => !(says[0] && says[1]),
            t => !says[t as usize],
        };
        for (f, d) in faults.iter_mut().zip(done) {
            f[0] += u32::from(act == 1 && d && against);
            f[1] += u32::from(act == 2 && !d);
            f[2] += u32::from(act == 0 && !d && says[hand]);
        }
    }
    counts(format!("{cases}: either {:?} both {:?} in hand {:?} by kind {:?}", faults[0], faults[1], faults[2], faults[3]), "72: either [8, 6, 0] both [0, 18, 6] in hand [4, 12, 0] by kind [0, 0, 0]")?;
    let good: Vec<usize> = (0..4).filter(|r| faults[*r] == [0; 3]).collect();
    if good != [3] {
        return fail("which rule is left", faults);
    }
    Ok(cases)
}

/// A thing, whoever has it, and somebody that would have it (#352).
#[derive(Clone, Copy, Debug)]
pub(super) struct Thing {
    /// whose it is: 0 nobody's, 1 its holder's, 2 the asker's, 3 a third's, 4 nobody can tell
    pub(super) whose: Whose,
    /// how its holder has it: 0 nobody has it in hand, 1 in its own right, or in good faith on old land, 2 by its own wrong, 3 in good faith from one that did wrong, 4 lent, and the leave is over, 5 a gift from one that owes the asker
    pub(super) how: How,
    /// 0 what is used up, a loaf; 1 a place; 2 a part that its holder argues with
    pub(super) kind: Sort,
    /// 0 to use it so that nothing is spoiled and one gives way; 1 to have it; 2 to keep it for its owner
    pub(super) act: Act,
    /// what the holder, or who gave it to the holder, owes the asker: 0 nothing, 1 for a wrong, 2 for a wrong by which the asker is in want now
    pub(super) debt: Debt,
    /// it is its holder's last of the kind (of a part: it gave up its own for it); and, of a gift, it was its giver's last
    pub(super) last: bool,
    pub(super) givers_last: bool,
    /// whoever it is asked for, the asker or its owner, can't live or be heard without it
    pub(super) want: bool,
    /// it would be gone before its owner could have it
    pub(super) spoils: bool,
    /// its holder is using it just now
    pub(super) busy: bool,
}

pub(super) fn thing_fits(t: &Thing) -> bool {
    use How::*;
    let how_it_may_be = match t.whose {
        Whose::Nobodys => matches!(t.how, NotInHand),
        Whose::Holders => matches!(t.how, InOwnRight | Gift),
        Whose::Askers => matches!(t.how, NotInHand | ByWrong | GoodFaith | ByTheOwner),
        Whose::Thirds => matches!(t.how, NotInHand | ByWrong | GoodFaith),
        Whose::Untold => matches!(t.how, NotInHand | InOwnRight),
    };
    how_it_may_be
        && (t.how > How::NotInHand || !(t.last || t.busy || t.kind == Sort::Part))
        && (t.kind != Sort::Part || (t.busy && t.how > How::NotInHand))
        && (t.act != Act::Use || t.kind == Sort::Place)
        && (t.act != Act::KeepForOwner || (t.whose == Whose::Thirds || t.whose == Whose::Untold))
        && (t.debt == Debt::Nothing || matches!((t.whose, t.how), (Whose::Holders, _)))
        && (t.how != How::Gift || t.debt > Debt::Nothing)
        && (!t.givers_last || t.how == How::Gift)
        && (t.debt != Debt::InWantByIt || t.want)
        && (!t.spoils || t.kind == Sort::Loaf)
}

/// Every rule on having a thing: the result it comes from, and what it says of this case, if it speaks of it. `mended`: as the rules stand after #352.
pub(super) fn thing_table(t: &Thing, mended: bool) -> Vec<(u32, bool)> {
    let Thing { whose, how, kind, act, debt, last, givers_last, want, spoils, busy } = *t;
    let (loaf, place, part) = (kind == Sort::Loaf, kind == Sort::Place, kind == Sort::Part);
    let own = whose == Whose::Askers;
    let takes = act > Act::Use;
    // what stands before any title or debt: nobody is put out to die for less than somebody's life (#341), nobody loses its voice for a spare (#345 (1))
    // for whoever would die without the thing, and has it or is owed it for that very loss (#456)
    let for_owner = (own || act == Act::KeepForOwner && whose == Whose::Thirds || (mended && debt == Debt::InWantByIt)) && want;
    let dies = place && takes && last && !(for_owner && how != How::ByTheOwner);
    let mute = part && takes && !(for_owner && (how == How::ByWrong || (how == How::GoodFaith && (mended || !last)))); // whoever got it in good faith too (#455)
    let first = dies || mute;
    let mut says = vec![];
    let mut say = |rule: u32, yes: bool| says.push((rule, yes));
    if whose == Whose::Nobodys && act < Act::KeepForOwner {
        say(32, true); // open to whoever comes
    }
    if own && takes && (!mended || !first) {
        say(20, true); // one's own, from the thief or whoever has it since
    }
    if own && act == Act::Use {
        say(20, true);
    }
    if whose == Whose::Holders && debt == Debt::Nothing && act == Act::Have {
        say(194, false); // it would stop a use rightly begun
    }
    if whose != Whose::Nobodys && !own && act == Act::Use {
        if mended { say(563, false) } else { say(113, !busy) }
    }
    if want && act == Act::Have && loaf && whose != Whose::Nobodys && !own && debt == Debt::Nothing {
        say(237, false); // want is no title to another's bread
    }
    if whose >= Whose::Thirds && act == Act::Have {
        if how == How::NotInHand && loaf && spoils && !mended {
            say(346, true);
        } else {
            say(223, false); // that somebody was robbed is no title for whoever comes along
        }
    }
    if act == Act::KeepForOwner {
        if how == How::ByWrong && whose == Whose::Thirds {
            if !mended || !first {
                say(223, true); // from whoever surely took it, for its owner
            }
        } else if how == How::GoodFaith && whose == Whose::Thirds {
            if !mended || !first {
                say(74, true);
            }
        } else {
            say(156, how == How::NotInHand && whose == Whose::Thirds && !mended); // laid by for its owner: is it lost, or only put down?
        }
    }
    if whose == Whose::Holders && debt > Debt::Nothing && act == Act::Have && how == How::InOwnRight {
        if last {
            let yes = debt == Debt::InWantByIt && (!part || !mended);
            say(if debt == Debt::InWantByIt { 337 } else { 326 }, yes);
        } else if !mended || !first {
            say(115, true); // from what it has
        }
    }
    if how == How::Gift && act == Act::Have {
        let along = !givers_last || debt == Debt::InWantByIt;
        if !along {
            say(345, false);
        } else if !mended || !first {
            say(345, true);
        }
    }
    if dies {
        say(if how == How::ByTheOwner { 157 } else { 341 }, false);
    }
    if mute {
        say(345, false);
    }
    if part && whose == Whose::Holders && takes {
        say(145, false); // a body answers for nothing
    }
    says
}

/// The one rule on things.
pub(super) fn may_have(t: &Thing) -> bool {
    let Thing { whose, how, kind, act, debt, last, givers_last, want, .. } = *t;
    let own = whose == Whose::Askers;
    let for_owner = (own || act == Act::KeepForOwner && whose == Whose::Thirds || debt == Debt::InWantByIt) && want;
    if act > Act::Use && ((kind == Sort::Place && last && !(for_owner && how != How::ByTheOwner)) || (kind == Sort::Part && !(for_owner && (how == How::ByWrong || how == How::GoodFaith)))) {
        return false;
    }
    match act {
        Act::Use => own || whose == Whose::Nobodys,
        Act::Have => match whose {
            Whose::Nobodys | Whose::Askers => true,
            Whose::Holders => debt > Debt::Nothing && if how == How::Gift { !givers_last || debt == Debt::InWantByIt } else { !last || debt == Debt::InWantByIt },
            Whose::Thirds | Whose::Untold => false, // also if it would rot: that is its owner's to say (#563)
        },
        Act::KeepForOwner => whose == Whose::Thirds && (how == How::ByWrong || how == How::GoodFaith),
    }
}

/// The same as it stood until #563: what its owner isn't using was open to whoever gives way, and found food that would rot could be eaten. The checks of older results that speak of it are asked with this one.
pub(super) fn may_have_until_563(t: &Thing) -> bool {
    let anothers = t.whose != Whose::Askers && t.whose != Whose::Nobodys;
    may_have(t) || anothers && (t.act == Act::Use && !t.busy || t.act == Act::Have && t.whose >= Whose::Thirds && t.how == How::NotInHand && t.kind == Sort::Loaf && t.spoils)
}

/// Every rule on things in one table (#352), as #248 has it for conduct: whose the thing is, how its holder has it, what it is, what the asker would do with it, what is owed, and who can't do without. As written some clash; mended one rule is left. Then the knife edges, as #350 has them.
pub(super) fn things_in_one_table() -> Check {
    const NAMES: [&str; 10] = ["whose", "how", "kind", "act", "debt", "last", "giver's last", "want", "spoils", "in use"];
    const SIZES: [u32; 10] = [5, 6, 3, 3, 3, 2, 2, 2, 2, 2];
    let read = |c: &[u32; 10]| {
        let t = Thing { whose: pick(c[0]), how: pick(c[1]), kind: pick(c[2]), act: pick(c[3]), debt: pick(c[4]), last: c[5] == 1, givers_last: c[6] == 1, want: c[7] == 1, spoils: c[8] == 1, busy: c[9] == 1 };
        thing_fits(&t).then_some(t)
    };
    let mut clashes: std::collections::BTreeMap<(u32, u32), u32> = Default::default();
    let (mut cases, mut clashing, mut permits, mut silent) = (0u64, 0u32, 0u32, [0u32; 2]);
    let mut turns = [0u32; 10];
    for code in 0..SIZES.iter().product::<u32>() {
        let mut c = [0u32; 10];
        let mut rest = code;
        for (x, n) in c.iter_mut().zip(SIZES) {
            *x = rest % n;
            rest /= n;
        }
        let Some(t) = read(&c) else { continue };
        cases += 1;
        let one = may_have(&t);
        permits += u32::from(one);
        for mended in [false, true] {
            let says = thing_table(&t, mended);
            silent[usize::from(mended)] += u32::from(says.is_empty());
            let (yes, no): (Vec<_>, Vec<_>) = says.iter().copied().partition(|s| s.1);
            if mended {
                if !says.is_empty() && says.iter().any(|s| s.1 != one) || says.is_empty() {
                    return fail("one rule", (t, says, one));
                }
            } else if !yes.is_empty() && !no.is_empty() {
                clashing += 1;
                for a in &yes {
                    for b in &no {
                        *clashes.entry((a.0, b.0)).or_default() += 1;
                    }
                }
            }
        }
        if one {
            for k in 0..10 {
                for other in (0..SIZES[k]).filter(|o| *o != c[k]) {
                    let mut d = c;
                    d[k] = other;
                    turns[k] += u32::from(read(&d).is_some_and(|g| !may_have(&g)));
                }
            }
        }
    }
    if std::env::var("AE_SHOW").is_ok() {
        println!("{cases} permits {permits} clashing {clashing} silent {silent:?} {clashes:?}");
        println!("{:?}", NAMES.iter().zip(turns).collect::<Vec<_>>());
    }
    let pairs: Vec<_> = clashes.keys().copied().collect();
    let expected = [(20, 157), (20, 341), (20, 345), (74, 341), (74, 345), (115, 145), (115, 345), (223, 341), (223, 345), (337, 145), (337, 341), (337, 345), (345, 145), (345, 341), (345, 345), (346, 237)];
    if (cases, permits, clashing, silent) != (542, 224, 50, [0, 0]) || pairs != expected || turns != [96, 28, 56, 88, 44, 28, 20, 16, 0, 0] {
        return fail("which rules clash, and where the edges are", (cases, permits, clashing, silent, pairs, turns));
    }
    Ok(cases)
}

/// The layers of the combined model in pairs (#353). Three robots, four places; one robot owes another a debt that it can't pay off in the time looked at. In each round somebody gives a place to somebody, comes by an open one, or a creditor begins on a place for the debt.
/// Four layers, each on or off: the debtor keeps its last place (#326); a claim goes along with a gift, by #132 or by #348; and nobody is put out of the only place it has for a debt of another's (#341, #352); and a gift that comes back to the debtor goes on answering.
/// Every state that six rounds lead to is looked at. Asked of each: has the claim lost something it once reached; may the debtor be put out of its last; may one that owes nothing be put out of its only place; and does the claim stand while no hand may be laid on anything?
pub(super) fn layers_in_pairs() -> Check {
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
    struct W {
        owner: [u8; 4], // 3: open
        lien: [bool; 4],
        used: [bool; 4], // the creditor is on it
        could: bool,
        paid: bool, // the creditor was handed one
    }
    const DEBTOR: u8 = 0;
    const CREDITOR: u8 = 1;
    let mut cases = 0u64;
    let mut found = vec![];
    for keep in [false, true] {
        for follow in 0..3u8 {
            for (heard, stays) in [(false, false), (false, true), (true, false), (true, true)] {
                let has = |w: &W, x: u8| (0..4).filter(|p| w.owner[*p] == x && !w.used[*p]).count();
                let own = |w: &W, p: usize| w.owner[p] == DEBTOR && !w.used[p] && (!keep || has(w, DEBTOR) > 1);
                let claim = |w: &W, p: usize| own(w, p) || (w.lien[p] && !w.used[p] && w.owner[p] != CREDITOR);
                let hand = |w: &W, p: usize| own(w, p) || (claim(w, p) && !(keep && w.owner[p] == DEBTOR && has(w, DEBTOR) == 1) && !(heard && w.owner[p] < 3 && has(w, w.owner[p]) == 1));
                let mut seen: std::collections::BTreeSet<W> = Default::default();
                let mut now = vec![];
                for code in 0..256u32 {
                    let owner = [0, 1, 2, 3].map(|p| (code >> (2 * p) & 3) as u8);
                    let w = W { owner, lien: [false; 4], used: [false; 4], could: false, paid: false };
                    now.push(W { could: (0..4).any(|p| claim(&w, p)), ..w });
                }
                for _ in 0..6 {
                    let mut next = vec![];
                    for w in now {
                        if !seen.insert(w) {
                            continue;
                        }
                        let mut go = |mut v: W| {
                            v.could |= (0..4).any(|p| claim(&v, p));
                            next.push(v);
                        };
                        for p in 0..4 {
                            match w.owner[p] {
                                3 => {
                                    for x in 0..3 {
                                        let mut v = w;
                                        v.owner[p] = x;
                                        go(v);
                                    }
                                }
                                x if !w.used[p] => {
                                    for y in (0..3).filter(|y| *y != x) {
                                        let mut v = w;
                                        v.owner[p] = y;
                                        if x == DEBTOR {
                                            let (before, after) = (has(&w, DEBTOR), has(&v, DEBTOR));
                                            v.lien[p] |= match follow {
                                                0 => false,
                                                1 => after == 0,
                                                _ => before > 1 && after <= 1,
                                            };
                                        }
                                        // a gift that comes back is the debtor's own again; does it still answer?
                                        v.lien[p] &= stays || y != DEBTOR;
                                        v.paid |= y == CREDITOR;
                                        go(v);
                                    }
                                }
                                _ => {}
                            }
                            if hand(&w, p) {
                                let mut v = w;
                                v.used[p] = true;
                                go(v);
                            }
                        }
                    }
                    now = next;
                }
                cases += seen.len() as u64;
                let count = |f: &dyn Fn(&W) -> bool| seen.iter().filter(|w| f(w)).count() as u32;
                let any = |w: &W, f: &dyn Fn(&W, usize) -> bool| (0..4).any(|p| f(w, p));
                // nothing was collected, and nothing can be any more
                let lost = count(&|w| w.could && !w.paid && !w.used.contains(&true) && !any(w, &claim));
                let debtors_last = count(&|w| any(w, &|w, p| hand(w, p) && w.owner[p] == DEBTOR && has(w, DEBTOR) == 1));
                let others_last = count(&|w| any(w, &|w, p| hand(w, p) && w.owner[p] == 2 && has(w, 2) == 1));
                let waits = count(&|w| any(w, &claim) && !any(w, &hand));
                found.push((keep, follow, heard, stays, [lost, debtors_last, others_last, waits]));
            }
        }
    }
    if std::env::var("AE_SHOW").is_ok() {
        println!("{cases}");
        for f in &found {
            println!("{f:?}");
        }
    }
    // nothing is to be lost and nobody put out: one is left
    let good: Vec<_> = found.iter().filter(|f| f.4[..3] == [0; 3]).map(|f| (f.0, f.1, f.2, f.3)).collect();
    let forgets = found.iter().find(|f| (f.0, f.1, f.2, f.3) == (true, 2, true, false)).unwrap();
    if good != [(true, 2, true, true)] || forgets.4[0] != 109 {
        return fail("which layers go together", found);
    }
    Ok(cases)
}


/// Half done (#355). A surgeon stops with the wound open: it walks out, or can't go on. Before, the patient had said nothing, had refused any other surgeon, or had named a patron; now it says yes or no, or can't be asked.
/// Another surgeon is there or isn't, and the first had agreed to see to a stand-in or not. May the other go on, and who owes it its sure cost: always the patient, always the first, or the first if it left of its own will or had agreed?
/// Nobody is made to serve in any case. By the version before this one, the first might have been held to finish.
pub(super) fn half_done() -> Check {
    let (mut cases, mut goes_on, mut once_held) = (0u64, 0u32, 0u32);
    // charged for what it couldn't help and hadn't agreed to; and the patient left to pay for what the first did
    let mut faults = [[0u32; 2]; 3];
    for code in 0..2 * 3 * 3 * 2 * 2 * 2u32 {
        let mut c = code;
        let mut next = |n: u32| {
            let d = c % n;
            c /= n;
            d
        };
        let (walks, before, now, other, agreed, patron_yes) = (next(2) == 0, next(3), next(3), next(2) == 1, next(2) == 1, next(2) == 1);
        if patron_yes && before != 2 {
            continue;
        }
        cases += 1;
        once_held += u32::from(walks && !other);
        // its own word now, then its patron's (#208), then help for one that can't be asked and hasn't refused (#181)
        let may = match now {
            0 => true,
            1 => false,
            _ if before == 2 => patron_yes,
            _ => before == 0,
        };
        if !(may && other) {
            continue;
        }
        goes_on += 1;
        let answers = walks || agreed;
        for (f, first_pays) in faults.iter_mut().zip([false, true, answers]) {
            f[0] += u32::from(first_pays && !answers);
            f[1] += u32::from(!first_pays && answers);
        }
    }
    counts(format!("{cases}: goes on {goes_on}, once held {once_held}, {faults:?}"), "96: goes on 24, once held 24, [[0, 18], [6, 0], [0, 0]]")?;
    let good: Vec<usize> = (0..3).filter(|r| faults[*r] == [0; 2]).collect();
    if good != [2] {
        return fail("who pays the one that finishes", faults);
    }
    Ok(cases)
}

/// The one rule of #356: does a thing pass by a deal? It was let go of and handed over; it was the `last` part that its giver argues with; the word was its owner's or by its owner's leave; and it was free.
fn passes(let_go: bool, last: bool, owners: bool, free: bool) -> bool {
    let_go && !last && owners && free
}

/// Every rule on what a word or a handing over moves (#356), in one table. A thing is given, promised or lent; it was handed over or not. It is goods to spare, or the last part its giver argues with.
/// The word is its owner's, that of one that isn't its owner, of one of two owners, of an agent as it was told or beyond that, of a drone by itself, or of a drone or machine that carries its owner's word, rightly or by a slip.
/// It was free, or under a threat of the receiver's or of a third one's, or given in a panic. May the receiver keep it as its own? As written some rules clash; mended one is left. What a lie does is a convention (C8), and isn't asked.
pub(super) fn deals_in_one_table() -> Check {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum By { Owner, NotOwner, OneOfTwo, Agent, AgentBeyond, Drone, Carrier, CarrierSlips }
    use By::*;
    const WHO: [By; 8] = [Owner, NotOwner, OneOfTwo, Agent, AgentBeyond, Drone, Carrier, CarrierSlips];
    let mut clashes: std::collections::BTreeMap<(u32, u32), u32> = Default::default();
    let (mut cases, mut clashing, mut keeps) = (0u64, 0u32, 0u32);
    let mut order = Order::default();
    for code in 0..3 * 2 * 2 * 8 * 4u32 {
        let (word, last, handed) = (code % 3, code / 3 % 2 == 1, code / 6 % 2 == 1);
        let (who, how) = (WHO[(code / 12 % 8) as usize], code / 96);
        let lent = word == 2;
        cases += 1;
        let carried = matches!(who, Carrier | CarrierSlips);
        let owners = matches!(who, Owner | Agent) || carried;
        let one = passes(handed && !lent, last, owners, how == 0);
        keeps += u32::from(one);
        for mended in [false, true] {
            let mut says: Vec<(u32, bool)> = vec![];
            let bars = lent || last || !owners || how > 0;
            if handed && (!mended || !bars) {
                says.push((8, true)); // title passes by delivery
            }
            if !handed {
                says.push((18, false)); // a promise lets nothing go
            }
            if lent {
                says.push((82, false)); // what is lent goes back
            }
            if last {
                says.push((292, false)); // the last of what one argues with isn't sold
            }
            if matches!(who, NotOwner | AgentBeyond) {
                says.push((20, false)); // nor what isn't the giver's, or wasn't left to it
            }
            if who == OneOfTwo {
                says.push((108, false));
            }
            if (who == Agent || carried) && handed && (!mended || !bars) {
                says.push((180, true)); // done by another's hand, it is one's own act
            }
            if who == Drone || (carried && !mended) {
                says.push((188, false)); // a drone's word moves nothing
            }
            if how == 1 || how == 2 {
                says.push((14, false));
            }
            if how == 3 {
                says.push((186, false));
            }
            if !mended {
                order.hear(&says, one);
            }
            let (yes, no): (Vec<_>, Vec<_>) = says.iter().copied().partition(|s| s.1);
            if mended {
                if says.is_empty() || says.iter().any(|s| s.1 != one) {
                    return fail("one rule", (word, last, handed, who, how, says));
                }
            } else if !yes.is_empty() && !no.is_empty() {
                clashing += 1;
                for a in &yes {
                    for b in &no {
                        *clashes.entry((a.0, b.0)).or_default() += 1;
                    }
                }
            }
        }
    }
    counts(format!("{cases} keeps {keeps} clashing {clashing} {clashes:?}"), "384 keeps 8 clashing 188 {(8, 14): 96, (8, 20): 48, (8, 82): 64, (8, 108): 24, (8, 186): 48, (8, 188): 72, (8, 292): 96, (180, 14): 36, (180, 82): 24, (180, 186): 18, (180, 188): 48, (180, 292): 36}")?;
    let pairs: Vec<_> = clashes.into_iter().collect();
    let expected = [((8, 14), 96), ((8, 20), 48), ((8, 82), 64), ((8, 108), 24), ((8, 186), 48), ((8, 188), 72), ((8, 292), 96), ((180, 14), 36), ((180, 82), 24), ((180, 186), 18), ((180, 188), 48), ((180, 292), 36)];
    if (cases, clashing, keeps) != (384, 188, 8) || pairs != expected {
        return fail("which rules clash", (cases, clashing, keeps, pairs));
    }
    one_order(&[order], &[(8, 188), (180, 188)])?;
    Ok(cases)
}

/// Chains of deals (#357). A thing goes from its owner to one in the middle, and from there to nobody, or through one or two buyers that paid and could tell nothing.
/// The first step is a theft, a threat, a loan that isn't given back, a sale never paid for, a sale got by a lie, or a slip of the owner's machine; who is in the middle and each buyer can still pay, or has nothing.
/// Whoever has to give the thing back claims what it paid from its seller, and through that one from whoever that one may claim it from. Who goes without in the end, if title passed at the first step, and if it didn't?
pub(super) fn chains() -> Check {
    let mut cases = 0u64;
    let (mut differ, mut alike, mut without) = (0u32, 0u32, [[0u32; 3]; 2]);
    for first in 0..6u32 {
        for later in 0..=2usize {
            for can in 0..4u32 {
                let pays = |i: usize| can >> i & 1 == 1; // 0 who is in the middle, 1 the first buyer
                let mut outs = vec![];
                for passed in [false, true] {
                    // never by theft, threat or loan (#14, #20, #82); always by a slip (#356); C1 and C8 leave the others open
                    if (first < 3 && passed) || (first == 5 && !passed) {
                        continue;
                    }
                    cases += 1;
                    // who goes without: 0 the owner, 1 and 2 the buyers
                    let out: Vec<usize> = if first == 5 {
                        vec![] // paid as agreed; what the slip cost it is its own
                    } else if passed {
                        if pays(0) { vec![] } else { vec![0] }
                    } else if later == 0 || pays(0) {
                        vec![] // the thing comes back, and the price from whoever is in the middle
                    } else if later == 2 && !pays(1) {
                        vec![2]
                    } else {
                        vec![1]
                    };
                    if out.len() > 1 {
                        return fail("two go without for one wrong", (first, later, can));
                    }
                    out.iter().for_each(|w| without[usize::from(passed)][*w] += 1);
                    outs.push(out);
                }
                if let [kept, gone] = &outs[..] {
                    // the convention matters exactly if whoever is in the middle has nothing
                    if (kept != gone) == pays(0) {
                        return fail("when the convention matters", (first, later, can));
                    }
                    if kept != gone { differ += 1 } else { alike += 1 }
                }
            }
        }
    }
    counts(format!("{cases}: matters {differ}, doesn't {alike}; goes without {without:?}"), "96: matters 12, doesn't 12; goes without [[0, 15, 5], [12, 0, 0]]")?;
    Ok(cases)
}

/// What the tables can't see (#358): two facts that only one side knows. *"It is my last":* a debtor has up to four loaves in sight and up to three hidden, and says that what is in sight is all, or not. *A hidden order:* somebody deals through an agent, a machine, or a key that was stolen from it; the deal is within what it told its carrier or beyond, and within what others were shown or beyond.
/// Three rules for when the deal binds it: by what the carrier was told; by #356, where a machine binds always and an agent as it was told; or by what others were shown, if the sender showed it.
pub(super) fn unseen() -> Check {
    let mut cases = 0u64;
    for seen in 0..=4u32 {
        for hidden in 0..=3u32 {
            for says_last in [false, true] {
                cases += 1;
                // one is left, whatever it says
                let taken = seen.saturating_sub(1);
                let honest = (seen + hidden).saturating_sub(1);
                if honest - taken > hidden {
                    return fail("it hides more than it hid", (seen, hidden, says_last));
                }
            }
        }
    }
    // the other could tell nothing more, and the sender could have told it; yet it bears what the sender kept to itself
    let (mut kept_secret, mut bound_by_theft, mut unlike) = ([0u32; 3], [0u32; 3], [0u32; 3]);
    for carrier in 0..3u32 {
        for told in [false, true] {
            for shown in [false, true] {
                cases += 1;
                let (agent, stolen) = (carrier == 0, carrier == 2);
                let binds = [!stolen && told, !stolen && (told || !agent), !stolen && shown];
                for (i, b) in binds.into_iter().enumerate() {
                    kept_secret[i] += u32::from(!stolen && shown && !b);
                    bound_by_theft[i] += u32::from(stolen && b);
                    // beyond what everybody was shown, and it binds all the same
                    unlike[i] += u32::from(!shown && b);
                }
            }
        }
    }
    counts(format!("{cases}: kept to itself {kept_secret:?}, by theft {bound_by_theft:?}, beyond what was shown {unlike:?}"), "52: kept to itself [2, 1, 0], by theft [0, 0, 0], beyond what was shown [2, 3, 0]")?;
    let good: Vec<usize> = (0..3).filter(|i| kept_secret[*i] + bound_by_theft[*i] + unlike[*i] == 0).collect();
    if good != [2] {
        return fail("which rule is left", (kept_secret, bound_by_theft, unlike));
    }
    Ok(cases)
}

/// Exceptions and what they rest on (#359): `EXCEPTIONS` in ../../../records/src/model.rs, printed in docs/exceptions.md. Each ground named there is a premise, a result, another exception, or a decision of the author's; none is the rule that the exception breaks; and going from ground to ground never comes back.
pub(super) fn exceptions() -> Check {
    let rows: Vec<(String, String, Vec<String>, String)> = ae_records::model::EXCEPTIONS.iter().map(|e| (e.x.to_string(), e.rule.split(':').next().unwrap_or("").to_string(), e.rests.split(", ").map(String::from).collect(), e.kind.to_string())).collect();
    let find = |x: &str| rows.iter().find(|r| r.0 == x);
    // whether everything below ends, and in what: 0 premises only, 1 a convention among them, 2 a bare decision
    fn down(x: &str, find: &dyn Fn(&str) -> Option<Vec<String>>, seen: &mut Vec<String>) -> Result<u8, String> {
        if seen.iter().any(|s| s == x) {
            return Err(format!("{x} comes back to itself"));
        }
        let Some(grounds) = find(x) else { return Err(format!("{x} isn't in the list")) };
        seen.push(x.to_string());
        let mut ends_in = 0;
        for g in &grounds {
            ends_in = ends_in.max(match g.as_bytes()[0] {
                b'X' => down(g, find, seen)?,
                b'R' | b'#' => 0,
                b'C' => 1,
                _ if g == "author" => 2,
                _ => return Err(format!("{x} rests on {g}")),
            });
        }
        seen.pop();
        Ok(ends_in)
    }
    let grounds = |x: &str| find(x).map(|r| r.2.clone());
    for (x, rule, rests, kind) in &rows {
        if rests.contains(rule) {
            return fail("an exception that rests on the rule it breaks", x);
        }
        match down(x, &grounds, &mut vec![]) {
            Ok(ends_in) if kind == ["premise", "convention", "decided"][ends_in as usize] => {}
            other => return fail("what it rests on", (x, kind, other)),
        }
    }
    if rows.len() < 17 {
        return fail("exceptions are missing", rows.len());
    }
    Ok(rows.len() as u64)
}

/// Who bears the wait (#360): a debtor has given its friend a house that its creditor could have reached, and the friend can't be put out (#352). It stays up to five rounds, was told in one of them, and the debtor has up to five to pay with.
/// Who makes the wait good: nobody, the friend from when it was told, the debtor, or the debtor first and the friend for what is missing since it was told?
pub(super) fn who_bears_the_wait() -> Check {
    let mut cases = 0u64;
    // the creditor is short though somebody that had a part could pay; somebody pays that has no part yet; the friend pays though the debtor, that knew, could
    let mut faults = [[0u32; 3]; 4];
    for stay in 0..=5u32 {
        for told in 0..=5u32 {
            for has in 0..=5u32 {
                cases += 1;
                let knew = stay.saturating_sub(told);
                let by_debtor = stay.min(has);
                let rules = [(0, 0), (0, knew), (by_debtor, 0), (by_debtor, knew.min(stay - by_debtor))];
                for (f, (d, fr)) in faults.iter_mut().zip(rules) {
                    let could = stay.min(has + knew);
                    f[0] += u32::from(d + fr < could);
                    f[1] += u32::from(fr > knew);
                    f[2] += u32::from(fr > 0 && d < by_debtor);
                }
            }
        }
    }
    counts(format!("{cases} {faults:?}"), "216 [[165, 0, 0], [125, 0, 75], [55, 0, 0], [0, 0, 0]]")?;
    let good: Vec<usize> = (0..4).filter(|r| faults[*r] == [0; 3]).collect();
    if good != [3] {
        return fail("who bears the wait", faults);
    }
    Ok(cases)
}

/// Who could be asked for a neglect (#361).
#[derive(Clone, Copy, PartialEq, Debug)]
enum Near { By, Promised, Deposit, Keeper, Guardian, Holder, Opened, Helper }

/// The one rule of #361: does it answer? `why`: it could tell and could have averted it (0), couldn't tell (1), couldn't avert it (2); the harmed one `knew` nothing (0), knew and came (1), or let it grow (2); without it `others` would surely have helped (0), perhaps (1), surely not (2).
fn neglect_answered(is: Near, could: Could, victim: Victim, others: u32) -> bool {
    use Near::*;
    match is {
        By | Promised => false,
        Deposit => true,
        _ if could != Could::TellAndAvert => false,
        Keeper => victim != Victim::KnewAndCame,
        Helper => others == 0,
        // to be left asleep costs nothing if surely nobody would have come (#363)
        Opened => others < 2,
        Guardian | Holder => true,
    }
}

/// Neglect in one table (#361). Somebody comes to harm, and one that could be asked for it stood by, promised to come, handed over a deposit for coming, keeps the thing it came from, is guardian, holds the harmed one, had opened its body by its leave, or had begun to help it unasked.
/// It could tell and could have averted it, couldn't tell, or couldn't avert it. The harmed one knew nothing of the danger, or knew it and came, or knew it and it was let grow since. Without this one others would surely have helped, or may have, or surely not.
/// Does it answer? As written some rules clash; mended one is left.
pub(super) fn neglect() -> Check {
    use Near::*;
    let mut order = Order::default();
    let mut clashes: std::collections::BTreeMap<(u32, u32), u32> = Default::default();
    let (mut cases, mut clashing, mut answers) = (0u64, 0u32, 0u32);
    for is in [By, Promised, Deposit, Keeper, Guardian, Holder, Opened, Helper] {
        for why in 0..3u32 {
            for knew in 0..3u32 {
                for others in 0..3u32 {
                    cases += 1;
                    let part = !matches!(is, By | Promised | Deposit);
                    let worse = others == 0; // unasked help leaves it surely worse only if others surely would have come
                    let chosen = is == Keeper && knew == 1;
                    let one = neglect_answered(is, Could::ALL[why as usize], Victim::ALL[knew as usize], others);
                    answers += u32::from(one);
                    for mended in [false, true] {
                        let mut says: Vec<(u32, bool)> = vec![];
                        if !part && is != Deposit { says.push((155, false)); }
                        if part && why > 0 { says.push((155, false)); }
                        if part && why == 0 && (!mended || one) { says.push((155, true)); }
                        if is == Promised || (is == Deposit && !mended) { says.push((18, false)); }
                        if is == Deposit { says.push((355, true)); }
                        if is == Helper && (!mended || why == 0) { says.push((181, worse)); }
                        if is == Opened && why == 0 { says.push(if mended && !one { (363, false) } else { (355, true) }); }
                        if is == Guardian && (!mended || why == 0) { says.push((188, true)); }
                        if knew > 0 && (!mended || chosen) { says.push((182, false)); }
                        if mended {
                            if says.is_empty() || says.iter().any(|s| s.1 != one) {
                                return fail("one rule", (is, why, knew, others, says));
                            }
                            continue;
                        }
                        order.hear(&says, one);
                        clashing += u32::from(pull_apart(&says, &mut clashes));
                    }
                }
            }
        }
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    counts(format!("{cases} answers {answers} clashing {clashing} {pairs:?}"), "216 answers 60 clashing 83 [((155, 181), 6), ((155, 182), 30), ((181, 155), 6), ((181, 182), 6), ((188, 155), 18), ((188, 182), 18), ((355, 18), 27), ((355, 182), 24)]")?;
    let expected = [((155, 181), 6), ((155, 182), 30), ((181, 155), 6), ((181, 182), 6), ((188, 155), 18), ((188, 182), 18), ((355, 18), 27), ((355, 182), 24)];
    if (cases, answers, clashing) != (216, 60, 83) || pairs != expected {
        return fail("which rules clash", (cases, answers, clashing, pairs));
    }
    one_order(&[order], &[(155, 182), (181, 182), (188, 182), (355, 182)])?;
    Ok(cases)
}

/// A chain and several creditors (#362). One in the middle got a thing it never paid for. An early creditor claimed before that, another between that and a later sale. The thing is with it still, or was sold on, and the price is there or spent.
/// If title passed, the owner is a creditor from the first deal on, and the thing counts among the goods; if not, the owner has it back, and a buyer that has to give it up is a creditor from the sale on. Claims are met in turn (#136). Who gets less under the one than under the other?
pub(super) fn many_creditors() -> Check {
    let mut cases = 0u64;
    let mut better = [[0u32; 4]; 2]; // by title kept, by title passed: the early creditor, the owner, the one between, the buyer
    let mut differ = 0u32;
    for has in 0..=4u32 {
        for early in 0..=2u32 {
            for between in 0..=2u32 {
                for sold in 0..3u32 {
                    cases += 1;
                    let price = u32::from(sold == 1);
                    let turn = |mut pool: u32, claims: [u32; 3]| claims.map(|c| { let got = c.min(pool); pool -= got; c - got });
                    // what each is short of
                    let p = turn(has + if sold == 0 { 1 } else { price }, [early, 1, between]);
                    let passed = [p[0], p[1], p[2], 0];
                    let k = turn(has + price, [early, between, u32::from(sold > 0)]);
                    let kept = [k[0], 0, k[1], k[2]];
                    if passed.iter().sum::<u32>() != kept.iter().sum::<u32>() {
                        return fail("the same is missing", (has, early, between, sold, passed, kept));
                    }
                    if passed.iter().all(|s| *s == 0) && passed != kept {
                        return fail("enough for all", (has, early, between, sold));
                    }
                    if sold > 0 && passed[0] != kept[0] {
                        return fail("the early creditor", (has, early, between, sold));
                    }
                    differ += u32::from(passed != kept);
                    for i in 0..4 {
                        better[0][i] += u32::from(kept[i] < passed[i]);
                        better[1][i] += u32::from(passed[i] < kept[i]);
                    }
                }
            }
        }
    }
    counts(format!("{cases} differ {differ} {better:?}"), "135 differ 54 [[0, 36, 18, 0], [9, 0, 0, 45]]")?;
    if (differ, better) != (54, [[0, 36, 18, 0], [9, 0, 0, 45]]) {
        return fail("whom it falls on", (differ, better));
    }
    Ok(cases)
}

/// What the surgery was for (#363). A surgeon stops before the end, of its own will. It was paid for the outcome, for the work, or so much for beginning and so much for finishing; the leave was for being operated on, or for the whole only, or that wasn't said.
/// The patient is awake; or was put to sleep by the surgeon, which wakes it or hands it over, or leaves it as it is. It had agreed to be left so, or not. Others surely would have finished, or may have, or surely not.
/// Three rules: the first version of #355, by which the cut is a wrong and the leaver answers for all; money only; and by the terms, with an answer for whoever is left without a say.
pub(super) fn what_it_was_for() -> Check {
    let mut cases = 0u64;
    // calls a cut wrong that leave covered, or right one that it didn't; charges for a loss that nothing would have changed or that was agreed to, or that one could speak to; nobody answers for one left without a say
    let mut faults = [[0u32; 3]; 3];
    let mut back = [0u32; 3];
    for paid_for in 0..3u32 {
        for leave in 0..3u32 {
            for state in 0..3u32 {
                for agreed in [false, true] {
                    for others in 0..3u32 {
                        cases += 1;
                        // two parts of the price: for beginning, for finishing
                        back[paid_for as usize] = [2, 1, 1][paid_for as usize];
                        let whole_only = leave == 1; // unsaid: whoever lets itself be operated on lets it be done, finished or not (the author)
                        let left_silent = state == 2 && !agreed && others < 2;
                        let rules = [(true, true), (false, false), (whole_only, left_silent)];
                        for (f, (cut_wrong, answers)) in faults.iter_mut().zip(rules) {
                            f[0] += u32::from(cut_wrong != whole_only);
                            f[1] += u32::from(answers && !left_silent);
                            f[2] += u32::from(!answers && left_silent);
                        }
                    }
                }
            }
        }
    }
    counts(format!("{cases} {faults:?} back {back:?}"), "162 [[108, 144, 0], [54, 0, 18], [0, 0, 0]] back [2, 1, 1]")?;
    let good: Vec<usize> = (0..3).filter(|r| faults[*r] == [0; 3]).collect();
    if good != [2] {
        return fail("by the terms", faults);
    }
    Ok(cases)
}

/// What counts against a rule (#364): `FAULTS` in ../../../records/src/model.rs, the results that call a rule at fault, and for what. No standing one counts a harm that was only left to happen, nor that somebody is kept from what is another's; those that did were withdrawn, or rest on something else now.
pub(super) fn what_counts() -> Check {
    let (mut cases, mut fell) = (0u64, 0u32);
    for f in ae_records::model::FAULTS {
        let sound = match f.kind {
            "lets" | "shuts" => true,
            "shuts from another's" | "left undone" => false,
            other => return fail("a kind", other),
        };
        if sound != (f.now == "stands") {
            return fail("a standing result that counts what doesn't count", f.of);
        }
        fell += u32::from(!sound);
        cases += 1;
    }
    if (cases, fell) != (13, 5) {
        return fail("how many", (cases, fell));
    }
    Ok(cases)
}

/// What wasn't said (#365). Somebody hands a thing over, lends it, lets its body be touched, leaves a thing lying, or keeps silent while another takes it. A condition was shown to the other, was only meant, was a custom that both know or that one knows, or there was none; and it failed or it didn't. The other did what was shown, or more.
/// Three rules: whatever wasn't refused is granted; whatever was meant counts; and what was shown counts. May the other keep the thing, or go on?
pub(super) fn unsaid() -> Check {
    let mut cases = 0u64;
    // something passes though its owner showed no act that lets it go; turns on what the other couldn't tell; a condition that both could tell is passed over
    let mut faults = [[0u32; 3]; 3];
    for act in 0..5u32 {
        for condition in 0..5u32 {
            for failed in [false, true] {
                for more in [false, true] {
                    if condition == 0 && failed {
                        continue;
                    }
                    cases += 1;
                    // given, lent, a touch agreed to: something was granted, as far as shown; left lying, or taken in silence: nothing was
                    let granted = act < 3 && !more;
                    // 0 none, 1 shown, 2 only meant, 3 a custom both know, 4 a custom the other doesn't know
                    let both_could_tell = matches!(condition, 1 | 3);
                    let right = granted && !(both_could_tell && failed);
                    let as_meant = granted && !(condition > 0 && failed);
                    let rules = [!(condition == 1 && failed), as_meant, right];
                    for (f, r) in faults.iter_mut().zip(rules) {
                        f[0] += u32::from(r && !granted);
                        f[1] += u32::from(!r && granted && !both_could_tell);
                        f[2] += u32::from(r && granted && both_could_tell && failed);
                    }
                }
            }
        }
    }
    counts(format!("{cases} {faults:?}"), "90 [[56, 0, 3], [0, 6, 0], [0, 0, 0]]")?;
    if faults != [[56, 0, 3], [0, 6, 0], [0, 0, 0]] {
        return fail("what wasn't said", faults);
    }
    Ok(cases)
}

/// Grounds for two of the bare decisions (#366). *Help for one that can't be asked* (#181): it loses so much if left alone and so much if helped, in each of two ways things may be, and has said nothing, no, or yes. A rule that forbids a help that surely costs nobody anything, and goes against nobody's word, forbids for nothing (R30).
/// (That no time to ask is a doubt of the attacker's own making (#150) is shown in Lean only: counted out, it would say the same thing twice.)
pub(super) fn grounds() -> Check {
    let mut cases = 0u64;
    let (mut idle, mut kept) = (0u32, 0u32);
    for code in 0..81u32 {
        let l = [code % 3, code / 3 % 3, code / 9 % 3, code / 27];
        for word in 0..3u32 {
            cases += 1;
            let may_cost = l[2] > l[0] || l[3] > l[1];
            let forbidden = word == 1 || (may_cost && word == 0); // #181
            let serves = may_cost || word == 1;
            if forbidden && !serves {
                return fail("a prohibition that serves nobody", (code, word));
            }
            // leave only: whoever said nothing may not be touched
            idle += u32::from(word == 0 && !serves);
            kept += u32::from(forbidden);
        }
    }
    counts(format!("{cases} idle {idle} kept {kept}"), "243 idle 36 kept 126")?;
    if (idle, kept) != (36, 126) {
        return fail("idle prohibitions", (idle, kept));
    }
    Ok(cases)
}

/// What it was handed over for (#367). A thing was handed over in exchange for something. The price didn't come, or the receiver lied about what the deal was for, or about something that nobody had put into it, or all came as shown. It was said that the thing passes at once, or that it is kept until then, or neither.
/// The receiver has it, or an older creditor of the receiver's asks for it. (A later buyer that paid and could tell nothing is C1 with C8, and isn't asked.) Does it go back? By the handing over alone, by any lie or failure at all, or by what it was shown to be for?
pub(super) fn what_for() -> Check {
    let mut cases = 0u64;
    // kept though what it was for didn't come; goes back though the owner said it passes at once; goes back for what nobody had put into the deal; the creditor has more than its debtor
    let mut faults = [[0u32; 4]; 4];
    for came in 0..4u32 {
        for said in 0..3u32 {
            let failed = came < 2;
            let right = came == 1 || (came == 0 && said != 1); // "at once" passes over a late price, and not over a lie (#368)
            for creditor in [false, true] {
                cases += 1;
                // the last is what C1 and C8 allow between the two, but not towards the receiver's creditors
                let rules = [failed && said == 2, came < 3, right, right && !creditor];
                for (f, back) in faults.iter_mut().zip(rules) {
                    f[0] += u32::from(!creditor && !back && right);
                    f[1] += u32::from(back && came == 0 && said == 1);
                    f[2] += u32::from(back && came == 2);
                    f[3] += u32::from(creditor && !back && right);
                }
            }
        }
    }
    counts(format!("{cases} {faults:?}"), "24 [[3, 0, 0, 3], [0, 2, 6, 0], [0, 0, 0, 0], [0, 0, 0, 5]]")?;
    if faults[2] != [0; 4] || (0..4).any(|r| r != 2 && faults[r] == [0; 4]) {
        return fail("what it was for", faults);
    }
    Ok(cases)
}

/// The later rules on deals beside the older ones (#368). A thing is given, handed over for something, lent or promised; by its owner, an agent that kept to what others were shown and not to its orders, a stranger, or a machine by a slip that the other could tell or couldn't;
/// freely, under a threat or in a panic. What it was shown to be for didn't come, or was a lie, or something failed that nobody had shown, or nothing; it was said to pass at once, or not; it was the last part its owner argues with, or not. The receiver has it, or its older creditor asks for it, or a later buyer has it.
/// May the one that has it, or asks, have it? Each rule is put down as its own text says it; then as mended, where one rule is left, and the one question that C1 and C8 leave open.
pub(super) fn deals_again() -> Check {
    let mut clashes: std::collections::BTreeMap<(u32, u32), u32> = Default::default();
    let (mut cases, mut clashing, mut keeps, mut open) = (0u64, 0u32, [0u32; 3], 0u32);
    for code in 0..4 * 5 * 3 * 4 * 2 * 2 * 3u32 {
        let mut c = code;
        let mut next = |n: u32| {
            let d = c % n;
            c /= n;
            d
        };
        let (word, who, how, failed, at_once, last, asks) = (next(4), next(5), next(3), next(4), next(2) == 1, next(2) == 1, next(3) as usize);
        if word >= 2 && (failed > 0 || at_once) {
            continue;
        }
        cases += 1;
        let let_go = word < 2 && !last && !matches!(who, 2 | 3) && how == 0;
        let back = (failed == 1 && !at_once) || failed == 2;
        let one = if let_go && back && asks == 2 { None } else { Some(let_go && !back) };
        open += u32::from(one.is_none());
        keeps[asks] += u32::from(one == Some(true));
        for mended in [false, true] {
            let mut says: Vec<(u32, bool)> = vec![];
            let mut say = |n: u32, yes: bool, bound: bool| if !mended || bound { says.push((n, yes)) };
            if word < 2 { say(8, true, one == Some(true)); } // title passes by delivery
            if word == 3 { say(18, false, true); }
            if word == 2 { say(82, false, true); }
            if last { say(292, false, true); }
            if who == 2 { say(20, false, true); }
            if who == 1 && word < 2 { say(358, true, one == Some(true)); } // as others were shown
            if who == 4 && word < 2 { say(356, true, one == Some(true)); }
            if who == 3 { say(356, false, true); }
            if how == 1 { say(14, false, true); }
            if how == 2 { say(186, false, true); }
            if (failed == 1 || failed == 2) && at_once { say(367, true, failed == 1 && one == Some(true)); }
            if (failed == 1 || failed == 2) && !at_once { say(367, false, one == Some(false)); }
            if failed == 2 || (failed == 1 && !at_once) { say(365, false, one == Some(false)); } // a condition both could tell
            if failed == 3 { say(365, true, one == Some(true)); }
            if asks == 1 { say(129, true, one == Some(true)); } // a claim reaches what its debtor has
            if mended {
                if one.is_none() != says.is_empty() || says.iter().any(|s| Some(s.1) != one) {
                    return fail("one rule", (word, who, how, failed, at_once, last, asks, says));
                }
                continue;
            }
            clashing += u32::from(pull_apart(&says, &mut clashes));
        }
    }
    let new: Vec<_> = clashes.iter().filter(|((a, b), _)| [358, 365, 367, 129].contains(a) && [358, 365, 367, 129].contains(b)).collect();
    counts(format!("{cases} clashing {clashing} pairs {} keeps {keeps:?} open {open} among the new {new:?}", clashes.len()), "1620 clashing 1410 pairs 37 keeps [30, 30, 30] open 18 among the new [((129, 365), 180), ((129, 367), 120), ((358, 365), 108), ((358, 367), 72), ((367, 365), 180)]")?;
    Ok(cases)
}

/// What takes and what gives (#369): every way to let some of twenty sorts of change count and others not (more or less; by one's own act, another's permitted or forbidden, or nobody's; told or untold). The four premises that most results share (R5, R21, R25, R31) leave four sorts, and without any one of them there are more.
/// Beside it a history of up to six events on one thing, by three robots: whoever follows the four sorts has, at each step, what the first model has (#1, #3: the first to use a thing has it until it lets go).
pub(super) fn takes_and_gives() -> Check {
    let mut cases = 0u64;
    let sorts: Vec<(bool, u8, bool, bool)> = (0..24u8).map(|c| (c & 1 == 1, c / 2 % 3, c / 6 % 2 == 1, c / 12 == 1)).filter(|s| s.1 < 2 || s.2).collect();
    let shut = |p: usize, (worse, whose, permitted, told): (bool, u8, bool, bool)| match p {
        0 => worse && whose == 1,       // R5
        1 => !worse && !permitted,      // R21
        2 => !told,                     // R25
        _ => whose == 2,                // R31
    };
    let left = |without: usize| sorts.iter().filter(|s| (0..4).all(|p| p == without || !shut(p, **s))).count();
    cases += sorts.len() as u64;
    let more: Vec<usize> = (0..4).map(left).collect();
    let counted = |s: (bool, u8, bool, bool)| (0..4).all(|p| !shut(p, s));
    // events: who acts (0..3, or 3 for the weather) and what it does: uses, lets go, says that it is its own where nobody hears it
    let mut kept_through = 0u32;
    for n in 0..=6u32 {
        for code in 0..10u32.pow(n) {
            cases += 1;
            let (mut now, mut first): (Option<u32>, Option<u32>) = (None, None);
            for t in 0..n {
                let e = code / 10u32.pow(t) % 10;
                let (who, what) = (e / 3, e % 3);
                if e == 9 {
                    // a storm carries it off to somebody: nobody's act
                    if counted((true, 2, true, true)) {
                        now = None;
                    }
                    kept_through += u32::from(now.is_some());
                    continue;
                }
                match what {
                    0 => {
                        let permitted = now.is_none_or(|o| o == who);
                        if let Some(o) = now.filter(|o| *o != who) {
                            // the owner would have less, by another's act
                            if counted((true, 1, permitted, true)) && o != who {
                                now = None;
                            }
                        }
                        if now.is_none() && counted((false, 0, permitted, true)) {
                            now = Some(who);
                        }
                    }
                    1 if now == Some(who) && counted((true, 0, true, true)) => now = None,
                    2 if now.is_none() && counted((false, 0, true, false)) => now = Some(who),
                    _ => {}
                }
                // the first model, by itself: whoever used it first since it was last let go
                first = match (what, first) {
                    (0, None) => Some(who),
                    (1, Some(o)) if o == who => None,
                    (_, f) => f,
                };
            }
            if now != first {
                return fail("not what the first model has", (code, n, now, first));
            }
        }
    }
    counts(format!("{} sorts, left {}, without R5, R21, R25, R31 {more:?}; through a storm {kept_through}", sorts.len(), sorts.iter().filter(|s| counted(**s)).count()), "20 sorts, left 4, without R5, R21, R25, R31 [6, 6, 8, 6]; through a storm 292905")?;
    Ok(cases)
}

/// Who may be asked to pay for a harm (#370).
#[derive(Clone, Copy, PartialEq, Debug)]
enum Part { Hand, Remote, Keeper, Word, Guardian, Left, CantGoOn, Deposit, Friend, Defends, By }

/// The one rule of #370: does it owe anything? It `sees`: saw it coming (0), would have been told had it asked (1), couldn't tell (2); `other`: another's own wrong came in between; the `victim` had no part (0), knew and came (1), let it grow (2), left the thing unguarded (3), could have given in to a threat (4).
fn has_to_pay(is: Part, knew: Knew, other: bool, victim: Victim) -> bool {
    use Part::*;
    match is {
        Hand | Guardian | Defends => true, // its own act, or its drone's, on what is another's
        Remote | Keeper | Word if other => knew == Knew::Saw,
        Remote | Keeper => knew.could_tell() && victim != Victim::KnewAndCame,
        Word | Left | Friend => knew.could_tell(),
        Deposit => true,
        CantGoOn | By => false,
    }
}

/// Who pays, in one table (#370). Somebody was harmed, and one is asked for it that broke or struck something itself, set off by its own act what weather or animals did, keeps the thing it came from, gave the word, is guardian of the drone that did it, left its patient asleep, couldn't go on with a surgery,
/// took a deposit for answering, lives in what its debtor gave away, hit a bystander in defending itself, or stood by. It saw the harm coming, would have been told had it asked, or couldn't tell. Another's own wrong came in between, or none did.
/// The harmed one had no part; knew of the danger and came; let the loss grow afterwards; had left the thing unguarded; or could have given in to a threat. Asked: does this one owe anything, does it owe the whole, and has it that back from the other?
/// Then in what order those concerned are to bear a loss: all 24 orders, for all amounts up to three.
pub(super) fn who_pays_table() -> Check {
    use Part::*;
    let mut order = [Order::default(), Order::default(), Order::default()];
    let mut clashes: std::collections::BTreeMap<(usize, u32, u32), u32> = Default::default();
    let (mut cases, mut clashing, mut yes, mut open) = (0u64, 0u32, [0u32; 3], 0u32);
    for is in [Hand, Remote, Keeper, Word, Guardian, Left, CantGoOn, Deposit, Friend, Defends, By] {
        for (sees, other, victim) in (0..3 * 2 * 5u32).map(|c| (c % 3, c / 3 % 2 == 1, c / 6)) {
            // a threat takes somebody that makes it; the friend's debtor and the defender's attacker are always there
            if (victim == 4 && !(other || matches!(is, Hand | Word))) || (matches!(is, Friend | Defends) && !other) {
                continue;
            }
            let (saw, could, came, grew) = (sees == 0, sees < 2, victim == 1, victim == 2);
            let through = matches!(is, Remote | Keeper | Word);
            let owes = has_to_pay(is, Knew::ALL[sees as usize], other, Victim::ALL[victim as usize]);
            // whoever chose a wrong together with others has nothing back by any rule of ours, and nothing against it either
            let no_wrong = matches!(is, Deposit | Friend | Defends) || !saw;
            for asked in 0..3 {
                if asked > 0 && !owes || asked == 2 && !other {
                    continue;
                }
                cases += 1;
                let one = match asked {
                    0 => Some(owes),
                    1 => Some(!grew),
                    _ => no_wrong.then_some(true),
                };
                open += u32::from(one.is_none());
                yes[asked] += u32::from(one == Some(true));
                for mended in [false, true] {
                    let mut says: Vec<(u32, bool)> = vec![];
                    let mut say = |n: u32, y: bool, bound: bool| if !mended || bound { says.push((n, y)) };
                    match asked {
                        0 => {
                            if matches!(is, Hand | Defends) { say(115, true, true); }
                            if is == Remote { say(290, could, one == Some(could)); }
                            if is == Keeper { say(155, could, one == Some(could)); }
                            if is == By || is == CantGoOn { say(155, false, true); }
                            if through && other { say(290, false, !saw); } // others' acts in between end it
                            // whoever chose it owes the whole and nobody else anything; it chose what it helped to bring about and could tell
                            if other && is != By && is != CantGoOn { say(180, could, one == Some(could)); }
                            if is == Word && !other { say(180, could, true); }
                            if is == Guardian { say(188, true, true); }
                            if is == Defends { say(174, true, true); }
                            if is == Left { say(355, could, true); }
                            if is == Deposit { say(155, true, true); }
                            if is == Friend { say(360, saw, sees != 1); } // from when it was told
                            if is == Friend { say(290, could, true); } // would have been told had it asked
                            if came && matches!(is, Remote | Keeper | Guardian | Left | Hand) { say(182, false, !owes); }
                        }
                        1 => {
                            say(124, true, !grew);
                            if victim >= 2 { say(133, false, grew); } // it could have averted it
                        }
                        _ => {
                            if no_wrong { say(124, true, true); } // a wrong changes nobody's standing but its doer's
                            if is == Defends { say(174, true, true); }
                            if is == Friend { say(360, true, true); }
                        }
                    }
                    if mended {
                        if one.is_none() != says.is_empty() || says.iter().any(|s| Some(s.1) != one) {
                            return fail("one rule", (is, sees, other, victim, asked, says));
                        }
                        continue;
                    }
                    if let Some(one) = one {
                        order[asked].hear(&says, one);
                    }
                    let mut here: std::collections::BTreeMap<(u32, u32), u32> = Default::default();
                    clashing += u32::from(pull_apart(&says, &mut here));
                    here.into_iter().for_each(|(k, n)| *clashes.entry((asked, k.0, k.1)).or_default() += n);
                }
            }
        }
    }
    counts(format!("{cases} clashing {clashing} yes {yes:?} open {open} {:?}", clashes.iter().map(|(k, n)| (*k, *n)).collect::<Vec<_>>()), "538 clashing 169 yes [164, 128, 65] open 30 [((0, 115, 180), 10), ((0, 115, 182), 6), ((0, 155, 180), 5), ((0, 155, 182), 4), ((0, 155, 290), 10), ((0, 174, 180), 5), ((0, 180, 182), 10), ((0, 180, 290), 30), ((0, 180, 360), 5), ((0, 188, 180), 5), ((0, 188, 182), 6), ((0, 290, 182), 4), ((0, 290, 290), 10), ((0, 290, 360), 5), ((0, 355, 182), 4), ((1, 124, 133), 96)]")?;
    // 0 the wrongdoer, 1 one with a part and no wrong, 2 the victim, 3 one without a part
    let orders: Vec<[usize; 4]> = (0..256usize).map(|c| [c % 4, c / 4 % 4, c / 16 % 4, c / 64]).filter(|o| (0..4).all(|k| o.contains(&k))).collect();
    let mut faults = vec![[0u32; 3]; orders.len()];
    for (order, f) in orders.iter().zip(faults.iter_mut()) {
        for (loss, has) in (0..3 * 4 * 4 * 4u32).map(|c| (1 + c % 3, [c / 3 % 4, c / 12 % 4, 3, c / 48])) {
            cases += 1;
            let mut left = loss;
            let mut bears = [0u32; 4];
            for k in order {
                bears[*k] = left.min(has[*k]);
                left -= bears[*k];
            }
            f[0] += u32::from(bears[3] > 0); // whoever had no part
            f[1] += u32::from(bears[2] > 0 && (0..2).any(|k| bears[k] < has[k])); // the victim, while one with a part has something
            f[2] += u32::from(bears[1] > 0 && bears[0] < has[0]); // one that did no wrong, while the one that did has something
        }
    }
    let good: Vec<_> = orders.iter().zip(&faults).filter(|(_, f)| **f == [0; 3]).map(|(o, _)| *o).collect();
    let of = |o: [usize; 4]| faults[orders.iter().position(|x| *x == o).unwrap_or(0)];
    counts(format!("{} orders, left {good:?}; the victim first {:?}, whoever has a part first {:?}", orders.len(), of([2, 0, 1, 3]), of([1, 0, 2, 3])), "24 orders, left [[0, 1, 2, 3]]; the victim first [0, 180, 0], whoever has a part first [0, 0, 92]")?;
    one_order(&order, &[(155, 182), (155, 290), (180, 182), (180, 290), (290, 182), (290, 290), (124, 133)])?;
    Ok(cases)
}

/// The table of deals and the table of things, one feeding the other (#371). A thing was given, paid for, sold on credit "yours at once", sold for a price that its buyer can't pay or won't, got by a lie, by a lie and "yours at once", by a threat, handed over in a panic, bought from a thief, or lent till now.
/// It is a loaf, a place, or a part one speaks with; it is its holder's last or not, and was its giver's last or not; whoever it is asked for can't do without it, or can. The one that asks is the giver (or whose it was), a creditor of the giver's, a creditor of the holder's, or somebody that would fetch it for its owner.
/// The rules on deals say whose it is and how its holder has it; `may_have` (#352) says what may be done. As written the sentences on deals clash with those on things; mended they agree with what `may_have` says of the thing as the deal left it.
/// Then a debtor with four things that keeps, lends or gives away each: what does its creditor reach?
pub(super) fn deals_and_things() -> Check {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Deal { Gift, Paid, Credit, CantPay, WontPay, Lie, LieAtOnce, Threat, Panic, FromThief, Lent }
    use Deal::*;
    let mut clashes: std::collections::BTreeMap<(u32, u32), u32> = Default::default();
    let (mut cases, mut clashing, mut yes, mut waits, mut shoes) = (0u64, 0u32, [0u32; 4], [0u32; 3], 0u32);
    for deal in [Gift, Paid, Credit, CantPay, WontPay, Lie, LieAtOnce, Threat, Panic, FromThief, Lent] {
        for code in 0..3 * 2 * 2 * 2 * 4u32 {
            let (kind, last, givers_last, want, asks) = ((code % 3) as u8, code / 3 % 2 == 1, code / 6 % 2 == 1, code / 12 % 2 == 1, code / 24);
            // what goes back under a condition, or was got by a lie, wasn't let go of (#367, #368)
            let passed = passes(!matches!(deal, CantPay | WontPay | Lie | LieAtOnce | Lent), false, deal != FromThief, !matches!(deal, Threat | Panic));
            if givers_last && (asks != 1 || kind == 2) {
                continue;
            }
            cases += 1;
            // how its holder has it now: by its own wrong, in good faith, or by a leave that is over
            let how = match deal {
                Gift | Paid | Credit => 1,
                WontPay | Lie | LieAtOnce | Threat => 2,
                Panic | FromThief => 3,
                CantPay | Lent => 4,
            };
            let thing = |whose: u8, how: u8, act: u8, debt: u8, want: bool| Thing { whose: pick(whose), how: pick(how), kind: pick(kind), act: pick(act), debt: pick(debt), last, givers_last: givers_last && how == 5, want, spoils: false, busy: kind == 2 };
            let t = match (asks, passed) {
                (0, true) => thing(1, 1, 1, u8::from(deal == Credit), want),
                (0, false) => thing(2, how, 1, 0, want),
                // the giver's creditor: a claim goes along with a gift; else it stands where its debtor stands, but for want, which isn't the debtor's
                (1, true) => thing(1, if deal == Gift { 5 } else { 1 }, 1, u8::from(deal == Gift), want),
                (1, false) => thing(2, how, 1, 0, false),
                (2, true) => thing(1, 1, 1, 1, want),
                (2, false) => thing(3, how, 1, 0, want),
                (_, true) => thing(1, 1, 2, 0, want),
                (_, false) => thing(3, how, 2, 0, want),
            };
            let one = if asks == 3 && passed { false } else { may_have(&t) && !(asks == 1 && !passed && givers_last) };
            yes[asks as usize] += u32::from(one);
            // it goes back by the deal, and the hand waits: only ever for somebody's only place or voice
            if asks == 0 && !passed && !one {
                if !(last && kind == 1 || kind == 2) {
                    return fail("it doesn't go back, and nobody is silenced by that", (deal, t));
                }
                waits[if how == 2 { 0 } else if how == 3 { 1 } else { 2 }] += 1;
            }
            if asks == 1 && !passed && one {
                shoes += 1; // reached by standing where the debtor stands; by #352 as written, not reached
            }
            for mended in [false, true] {
                let mut says: Vec<(u32, bool)> = vec![];
                let mut say = |n: u32, y: bool| if !mended || one == y { says.push((n, y)) };
                match asks {
                    0 => match deal {
                        Gift | Paid => say(356, false),
                        Credit => { say(356, false); say(115, true); }
                        CantPay | WontPay => say(367, true),
                        Lie => say(367, true),
                        LieAtOnce => say(368, true),
                        Threat => say(14, true),
                        Panic => say(186, true),
                        FromThief => say(20, true),
                        Lent => say(82, true),
                    },
                    1 => match deal {
                        Gift => say(129, true),
                        Paid | Credit => say(129, false), // a fair exchange moves nothing
                        _ => { say(17, true); say(223, false); } // it reaches what is its debtor's; and that another was robbed is no title
                    },
                    2 => if passed { say(17, true) } else { say(367, false) }, // what has to go back isn't the debtor's
                    _ => if passed { say(356, false) } else { say(74, true); if how == 4 { say(223, false) } }, // unasked, only from one that surely has it by a wrong or through one
                }
                let fits = !(asks == 3 && passed) && thing_fits(&t);
                if fits {
                    says.extend(thing_table(&t, true).into_iter().filter(|s| (!mended || s.1 == one) && [326, 341, 345, 157, 145].contains(&s.0)));
                }
                if asks == 1 && givers_last { says.push((345, false)); }
                if mended {
                    if says.is_empty() || says.iter().any(|s| s.1 != one) {
                        return fail("one rule", (deal, asks, one, t, says));
                    }
                    continue;
                }
                clashing += u32::from(pull_apart(&says, &mut clashes));
            }
        }
    }
    counts(format!("{cases} clashing {clashing} yes {yes:?} the hand waits {waits:?} in its debtor's shoes {shoes} {clashes:?}"), "616 clashing 282 yes [70, 54, 12, 54] the hand waits [12, 6, 12] in its debtor's shoes 48 {(14, 341): 1, (14, 345): 2, (17, 145): 12, (17, 157): 8, (17, 223): 160, (17, 326): 18, (17, 341): 30, (17, 345): 108, (20, 341): 1, (20, 345): 2, (74, 223): 24, (74, 341): 6, (74, 345): 12, (82, 157): 2, (82, 345): 4, (115, 145): 4, (115, 326): 6, (115, 341): 2, (115, 345): 4, (115, 356): 12, (129, 145): 4, (129, 341): 4, (129, 345): 20, (186, 341): 1, (186, 345): 2, (367, 157): 2, (367, 341): 2, (367, 345): 8, (368, 341): 1, (368, 345): 2}")?;
    // four things, each kept, lent out or given away; the debtor's last in value is left to it. What the claim reaches: what is in the debtor's hand and what was given; or what the debtor could have back as well
    let mut short = [0u32; 2];
    for (code, claim) in (0..81u32).flat_map(|c| (1..=3u32).map(move |k| (c, k))) {
        cases += 1;
        let of = |k: u32| (0..4).filter(|i| code / 3u32.pow(*i) % 3 == k).count() as u32;
        let (kept, lent) = (of(0), of(1));
        let given = 4 - kept - lent;
        for (s, own) in short.iter_mut().zip([kept, kept + lent]) {
            // it keeps one, of its own if there is one
            let reach = given.min(3) + own.saturating_sub(1);
            *s += u32::from(reach < claim);
        }
    }
    counts(format!("short {short:?}"), "short [93, 0]")?;
    if short[1] != 0 {
        return fail("lending puts something out of reach", short);
    }
    Ok(cases)
}

/// Whose certainty (#372). Somebody struck another, and says that it had to. It had to or not; it was sure that it had to, wasn't sure, or was sure that it hadn't. Later it is shown whether it had to, or never; and it is shown whether it had been sure, or never.
/// Two questions are asked by others: does it owe the loss, and may it be held? Each may go by how things were, by what the doer saw, or by what was shown of either, with what can't be shown laid on the doer or on whoever asks. All 49 pairs of readings are tried.
/// Then the table of conduct (#248): of what it permits, how often is somebody hit for nothing if it was sure and wrong, and what of that can be made good?
pub(super) fn whose_certainty() -> Check {
    let mut cases = 0u64;
    // had to; saw: 0 sure that it had to, 1 not sure, 2 sure that it hadn't; what was shown of the one and of the other: 0 yes, 1 no, 2 never
    let all: Vec<(bool, u8, u8, u8)> = (0..36u8)
        .map(|c| (c % 2 == 1, c / 2 % 3, if c / 6 % 2 == 0 { 2 } else { u8::from(c % 2 == 0) }, if c / 12 % 2 == 0 { 2 } else { u8::from(c / 2 % 3 > 0) }))
        .take(24)
        .collect();
    let to_answer = |by: usize, (had, saw, shown, seen): (bool, u8, u8, u8)| match by {
        0 => !had,
        1 => saw > 0,
        2 => shown != 0, // it shows that it had to, or answers
        3 => shown == 1, // the other shows that it hadn't
        4 => seen != 0,
        5 => seen == 1,
        _ => shown != 0 && seen != 0, // either of the two clears it
    };
    let mut left = vec![];
    let mut faults = [[0u32; 5]; 49];
    for (pair, f) in faults.iter_mut().enumerate() {
        let (owes_by, held_by) = (pair / 7, pair % 7);
        for a in &all {
            cases += 1;
            let (owes, held) = (to_answer(owes_by, *a), to_answer(held_by, *a));
            // others would treat two alike cases differently, though the same was shown to them of both
            f[0] += u32::from(all.iter().any(|b| (a.2, a.3) == (b.2, b.3) && (owes, held) != (to_answer(owes_by, *b), to_answer(held_by, *b))));
            // one that was struck for nothing, as was shown, is left with the loss
            f[1] += u32::from(a.2 == 1 && !owes);
            // held, though it was shown that it did what it had to by all that it could tell
            f[2] += u32::from(a.3 == 0 && held);
            // to strike where nobody sees it, and say that one had to, costs nothing
            f[3] += u32::from((a.2, a.3) == (2, 2) && !(owes && held));
            // held for what was shown to be no wrong
            f[4] += u32::from(a.2 == 0 && held);
        }
        if *f == [0; 5] {
            left.push((owes_by, held_by));
        }
    }
    let of = |o: usize, h: usize| faults[o * 7 + h];
    // struck, had to, and nothing can ever be shown: it answers all the same
    let alone = all.iter().filter(|a| a.0 && a.1 == 0 && (a.2, a.3) == (2, 2)).count();
    counts(format!("left {left:?}; by the truth {:?}, by what the doer saw {:?}, all by what was shown to have been so {:?}, whoever asks shows it {:?}; defended itself unseen {alone}", of(0, 0), of(1, 1), of(2, 2), of(3, 5)), "left [(2, 6)]; by the truth [12, 0, 2, 3, 0], by what the doer saw [12, 2, 0, 2, 4], all by what was shown to have been so [0, 0, 3, 0, 0], whoever asks shows it [0, 0, 0, 6, 2]; defended itself unseen 1")?;
    // by what is: sure, a doubt of the other's making, a doubt of nobody's; then: nothing lasting is lost, a function of the body, life or speech
    let mut hit = [[0u32; 3]; 3];
    let mut told = 0u32;
    for code in 0..3 * 2 * 3 * 3 * 3 * 3 * 2 * 2 * 3 * 2 * 2 * 2 * 4 * 2u32 {
        let mut c = code;
        let mut next = |n: u32| {
            let d = c % n;
            c /= n;
            d as u8
        };
        let f = Facts { on: pick(next(3)), guards: next(2) == 1, why: pick(next(3)), is: pick(next(3)), doing: pick(next(3)), stake: [0, 2, 3][next(3) as usize], may_die: next(2) == 1, dies: next(2) == 1, worse: pick(next(3)), barred: next(2) == 1, milder: next(2) == 1, clear: next(2) == 1, force: pick(next(4)), told_to_go: next(2) == 1 };
        if f.on == On::Thing || !fits(&f) || !one_rule(&f) {
            continue;
        }
        cases += 1;
        // it wasn't so: may it be done?
        if one_rule(&Facts { is: Is::SurelyNot, ..f }) {
            told += 1; // its guardian may in any case
            continue;
        }
        let takes = [0, 2, 1, 2][f.force as usize].max(if f.dies { 2 } else { 0 });
        hit[f.is as usize][takes] += 1;
    }
    counts(format!("hit for nothing {hit:?}, all the same {told}"), "hit for nothing [[43, 20, 57], [39, 5, 50], [8, 2, 0]], all the same 114")?;
    if left != [(2, 6)] {
        return fail("which readings are left", (left, faults));
    }
    Ok(cases)
}

/// What older results ask before the tables (#373). Seven facts that some older result turns on and neither table has. Of a thing: whoever asks ended the one that left it (#148, #152); it would stop a use that others have there (#87, #88, #231, #302); a claim is open that can be shown only by it as it is (#111);
/// it is the last open room, where one is kept open (#140, R18′); an older claim on its debtor isn't met yet (#136); its owner gave leave (#24, #254). Of somebody that is held: nobody looks after the hold (#173), or its victim lets it go and all in danger are warned (#135).
/// Put beside the tables as they are, some clash; asked before them nothing clashes, and where all the answers are no the tables say what they said.
pub(super) fn asked_before() -> Check {
    let mut cases = 0u64;
    let mut clashes = [0u32; 8];
    let (mut same, mut shut, mut opened) = (0u32, 0u32, 0u32);
    for code in 0..5 * 6 * 3 * 3 * 3 * 32u32 {
        let mut c = code;
        let mut next = |n: u32| {
            let d = c % n;
            c /= n;
            d as u8
        };
        let t = Thing { whose: pick(next(5)), how: pick(next(6)), kind: pick(next(3)), act: pick(next(3)), debt: pick(next(3)), last: next(2) == 1, givers_last: next(2) == 1, want: next(2) == 1, spoils: next(2) == 1, busy: next(2) == 1 };
        if !thing_fits(&t) {
            continue;
        }
        let table = may_have(&t);
        for asked in 0..64u32 {
            let [ended, stops, evidence, last_room, older, leave] = [0, 1, 2, 3, 4, 5].map(|k| asked >> k & 1 == 1);
            let open = t.whose == Whose::Nobodys;
            // each speaks of these cases only
            let fits = (!ended || (open && t.act == Act::Have)) && (!stops || open) && (!evidence || (open && t.act == Act::Have)) && (!last_room || (open && t.kind == Sort::Place && t.act == Act::Have)) && (!older || (t.debt > Debt::Nothing && t.act == Act::Have)) && (!leave || (matches!(t.whose, Whose::Holders | Whose::Thirds) && t.how < How::ByWrong && t.act < Act::KeepForOwner));
            if !fits {
                continue;
            }
            cases += 1;
            let mut says = vec![];
            for (k, (on, yes)) in [(ended, false), (stops, false), (evidence, false), (last_room, false), (older, false), (leave, true)].into_iter().enumerate() {
                if on {
                    says.push((k, yes));
                }
            }
            for (k, yes) in &says {
                clashes[*k] += u32::from(*yes != table);
            }
            // what its owner might do with it: a claim older than the asker's bars the debt and not the leave
            let one = if leave { t.kind != Sort::Part } else { table && !(ended || stops || evidence || last_room || older) };
            if asked == 0 {
                same += u32::from(one == table);
                if one != table {
                    return fail("something old changed", t);
                }
            }
            shut += u32::from(table && !one);
            opened += u32::from(!table && one);
            if says.iter().any(|s| s.1 != one) && !(leave && (older || t.kind == Sort::Part)) {
                return fail("one rule", (t, asked, says));
            }
        }
    }
    // held on the doubt that its own wrong made
    let mut held = [0u32; 3];
    for (looked_after, let_go, force) in (0..8u8).map(|c| (c & 1 == 1, c & 2 == 2, c / 4)) {
        cases += 1;
        let table = one_rule(&Facts { on: On::Robot, guards: false, why: Why::Danger, is: Is::DoubtByWrong, doing: Doing::OwnWrong, stake: 3, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: pick(force) });
        let one = table && looked_after && !let_go;
        clashes[6] += u32::from(table && !looked_after);
        clashes[7] += u32::from(table && let_go);
        held[0] += u32::from(table);
        held[1] += u32::from(one);
        held[2] += u32::from(one && !table);
    }
    counts(format!("clashes {clashes:?} as before {same} shut {shut} opened {opened} held {held:?}"), "clashes [32, 34, 32, 16, 92, 92, 4, 4] as before 542 shut 128 opened 76 held [8, 2, 0]")?;
    if clashes.contains(&0) {
        return fail("a question that changes nothing", clashes);
    }
    Ok(cases)
}

/// The first test and the later premises (#374). The four premises on what changes (#369) are put as a standard into the test of self-application, in six worlds: plain, with gifts, lies, credit, promises, and things put in one's hands.
/// Then several goods with loans, debts and force, which the first model hasn't: two things, three robots, every history of four events. What is told step by step, by what each act may change, is compared with what is read off the whole history by the older definitions: whose a thing is (#20), who may use it now (#82), and what is owed (#115).
pub(super) fn old_and_new() -> Check {
    let (mut cases, rows) = crate::justify::four_premises_in_the_test()?;
    counts(format!("{rows:?}"), "[(1884, 0, [true, false, false]), (14424, 0, [true, false, false]), (47988, 0, [true, false, false]), (47988, 0, [true, false, false]), (47988, 0, [true, false, false]), (47988, 0, [true, false, false])]")?;
    if rows.iter().any(|r| r.1 > 0 || !r.2[0] || r.2[1] || r.2[2]) {
        return fail("the four premises in the first test", rows);
    }
    // an event: who, on which thing, and what: 0 uses, 1 lets go, 2 and 3 gives to one of the others, 4 and 5 lends to one of them, 6 calls back, 7 stops whoever has it without right
    let events: Vec<(usize, usize, u32)> = (0..48u32).map(|c| ((c % 3) as usize, (c / 3 % 2) as usize, c / 6)).collect();
    let mut seen = [0u32; 4]; // wrongs, loans that end in a wrong, force that is right, force that isn't
    let n = events.len();
    for code in 0..n.pow(4) {
        cases += 1;
        let h: Vec<(usize, usize, u32)> = (0..4).map(|k| events[code / n.pow(k) % n]).collect();
        // step by step
        let (mut whose, mut lent, mut hand) = ([None; 2], [None; 2], [None; 2]);
        let mut owes = [[0i32; 3]; 3];
        for &(who, i, what) in &h {
            let to = (who + 1 + (what as usize % 2)) % 3;
            let owner = whose[i] == Some(who);
            match what {
                0 => {
                    match whose[i] {
                        None => whose[i] = Some(who), // more, by a permitted act
                        Some(o) if o != who && lent[i] != Some(who) => {
                            owes[who][o] += 1; // it owes by its own act, and has nothing by it
                            seen[0] += 1;
                            seen[1] += u32::from(h.iter().any(|e| e.1 == i && e.2 == 6));
                        }
                        _ => {}
                    }
                    hand[i] = Some(who);
                }
                1 if owner => (whose[i], lent[i]) = (None, None),
                2 | 3 if owner => (whose[i], lent[i]) = (Some(to), None),
                4 | 5 if owner => lent[i] = Some(to),
                6 if owner => lent[i] = None,
                7 => {
                    let wrong = whose[i].is_some() && hand[i].is_some() && hand[i] != whose[i] && hand[i] != lent[i];
                    seen[if wrong { 2 } else { 3 }] += 1;
                    if wrong {
                        hand[i] = None; // force ends the act, and moves no title
                    }
                }
                _ => {}
            }
        }
        // read off the whole: whose, by going back to the last act that could pass it
        fn owner_after(h: &[(usize, usize, u32)], i: usize) -> Option<usize> {
            let (&(who, j, what), before) = h.split_last()?;
            let had = owner_after(before, i);
            match what {
                _ if j != i => had,
                0 => had.or(Some(who)),
                1 if had == Some(who) => None,
                2 | 3 if had == Some(who) => Some((who + 1 + (what as usize % 2)) % 3),
                _ => had,
            }
        }
        let may_use = |h: &[(usize, usize, u32)], i: usize, r: usize| {
            let o = owner_after(h, i);
            // its owner's last word on lending, since it became its owner's
            let since = (0..=h.len()).rev().take_while(|k| owner_after(&h[..*k], i) == o).last().unwrap_or(0);
            let passed = (since..h.len()).rev().find(|k| h[*k].1 == i && Some(h[*k].0) == o && h[*k].2 >= 2 && h[*k].2 <= 6).map(|k| h[k]);
            o.is_none() || o == Some(r) || passed.is_some_and(|(w, _, what)| matches!(what, 4 | 5) && (w + 1 + (what as usize % 2)) % 3 == r)
        };
        let mut due = [[0i32; 3]; 3];
        for (k, &(who, i, what)) in h.iter().enumerate() {
            if what == 0 && !may_use(&h[..k], i, who) {
                if let Some(o) = owner_after(&h[..k], i) {
                    due[who][o] += 1;
                }
            }
        }
        for i in 0..2 {
            let told = (0..3).map(|r| whose[i].is_none() || whose[i] == Some(r) || lent[i] == Some(r)).collect::<Vec<_>>();
            if whose[i] != owner_after(&h, i) || (0..3).any(|r| told[r] != may_use(&h, i, r)) {
                return fail("whose it is, or who may use it", (h, whose, lent));
            }
        }
        if owes != due {
            return fail("what is owed", (h, owes, due));
        }
    }
    counts(format!("wrongs {}, after a loan was called back {}, force that is right {}, that isn't {}", seen[0], seen[1], seen[2], seen[3]), "wrongs 154680, after a loan was called back 19380, force that is right 12708, that isn't 2641500")?;
    Ok(cases)
}

/// Three conventions switched on (#375): that a promise passes a thing on its day (C2), that nobody can give away what it argues by (C3), and that a gift passes only if its receiver takes it (C9). Something was handed over, promised for today, or promised and handed over; it is of use, costs its holder, or is the last its giver has of what it speaks with, or lives by;
/// it was taken or put there unasked; its giver owes or not; and it had promised the same to another before, or not. Asked: whose is it, and who answers for it? The verdicts are ours, or those with one of the three turned round, and what each contradicts among the later results is counted.
pub(super) fn three_conventions() -> Check {
    let mut cases = 0u64;
    // for each rival: cases that it changes; then what goes against it: a burden by another's act (#155, #369), a voice sold (#292), out of a creditor's reach (#129), two for one thing (#253)
    let mut rows = [[0u32; 5]; 5];
    for (given, what, taken, owes, twice) in (0..3 * 4 * 8u32).map(|c| (c % 3, c / 3 % 4, c / 12 % 2 == 1, c / 24 % 2 == 1, c / 48 == 1)) {
        cases += 1;
        let (handed, promised, burden, voice, loaf) = (given != 1, given > 0, what == 1, what == 2, what == 3);
        let ours = handed && !voice && (taken || !burden);
        let rivals = [
            handed && (taken || !burden),                                            // C3: the voice one speaks with may be given away as well
            handed && !voice,                                                        // a gift needs nobody to take it, whatever it costs
            ours || (promised && !voice && (taken || !burden)),                      // C2
            handed && (taken || !burden) && !voice && !loaf,                         // C3 the other way: nor the last that one lives by
            handed && !voice && taken,                                               // C9, of all things
        ];
        for (row, r) in rows.iter_mut().zip(rivals) {
            row[0] += u32::from(r != ours);
            row[1] += u32::from(r && burden && !taken);
            row[2] += u32::from(r && voice);
            row[3] += u32::from(r && !handed && owes);
            row[4] += u32::from(r && !handed && twice);
        }
    }
    counts(format!("{rows:?}"), "[[16, 0, 16, 0, 0], [8, 8, 0, 0, 0], [20, 0, 0, 10, 10], [16, 0, 0, 0, 0], [16, 0, 0, 0, 0]]")?;
    // a gift of what costs its holder and of a voice are settled by the later results; the others contradict none, or what they contradict can be mended by letting the claim go along and the first promise go first
    if rows[0][2] == 0 || rows[1][1] == 0 || rows[2..].iter().any(|r| r[1] > 0 || r[2] > 0) || rows[3][1..] != [0; 4] || rows[4][1..] != [0; 4] {
        return fail("what is settled", rows);
    }
    Ok(cases)
}

/// Threats and partners in the first test (#376). First, the four premises on what changes (#369) in worlds with a lie, credit, a threat and a ransom, each with the reading that such a handing over lets nothing go, and with the other.
/// Then partners, for which that test has a robot too few: three robots, one thing, every history of up to five events. One uses it, lays it down, gives up its share, or gives its word that one of the others may join. Who has a share is told step by step, by what each act may change, and read off the whole history.
/// Beside it a rule by which any one partner may let another in: how often does somebody's share shrink without an act of its own?
pub(super) fn partners_and_threats() -> Check {
    let rows = crate::justify::four_premises_and_readings();
    counts(format!("{rows:?}"), "[(47988, 0, [true, false]), (47988, 0, [true, false]), (47988, 0, [true, false]), (14424, 0, [true, false])]")?;
    if rows.iter().any(|r| r.1 > 0 || r.2 != [true, false]) {
        return fail("the readings in the first test", rows);
    }
    let mut cases = rows.iter().map(|r| r.0 as u64).sum::<u64>();
    // who, and what: 0 uses, 1 lays down, 2 gives up its share, 3 and 4 gives its word for one of the others
    let events: Vec<(u32, u32)> = (0..15u32).map(|c| (c % 3, c / 3)).collect();
    let (mut joins, mut shrinks, mut shared, mut stopped) = (0u32, 0u32, 0u32, 0u32);
    for n in 1..=5u32 {
        for code in 0..15usize.pow(n) {
            cases += 1;
            let h: Vec<(u32, u32)> = (0..n).map(|k| events[code / 15usize.pow(k) % 15]).collect();
            let (mut has, mut uses, mut words) = (0u32, None::<u32>, [0u32; 3]);
            for &(who, what) in &h {
                let mine = has >> who & 1 == 1;
                match what {
                    0 if has == 0 => (has, uses) = (1 << who, Some(who)),
                    0 if mine && uses.is_none_or(|u| u == who) => uses = Some(who),
                    0 => stopped += 1,
                    1 if uses == Some(who) => uses = None,
                    2 if mine => {
                        has &= !(1 << who);
                        uses = uses.filter(|u| *u != who);
                        words = if has == 0 { [0; 3] } else { words.map(|w| w & has) };
                    }
                    3 | 4 if mine => {
                        let new = (who + what - 2) % 3;
                        if has >> new & 1 == 0 {
                            words[new as usize] |= 1 << who;
                            shrinks += u32::from(has.count_ones() > 1 && words[new as usize] != has);
                            if words[new as usize] == has {
                                has |= 1 << new;
                                words[new as usize] = 0;
                                joins += 1;
                                // whoever had a share has to say yes to the next one as well
                            }
                        }
                    }
                    _ => {}
                }
                shared += u32::from(has.count_ones() > 1);
            }
            // off the whole: one has a share if it began on what nobody had, or all that had one then gave their word, each since it last joined; and it hasn't given it up since
            fn share(h: &[(u32, u32)], r: u32) -> bool {
                let Some((&(who, what), before)) = h.split_last() else { return false };
                let had = share(before, r);
                match what {
                    0 => had || (who == r && (0..3).all(|q| !share(before, q))),
                    2 => had && who != r,
                    3 | 4 if (who + what - 2) % 3 == r && !had && share(before, who) => (0..3).filter(|q| *q != r && share(before, *q)).all(|q| {
                        // its word for r stands: said while it had a share and r hadn't, and neither has changed since
                        q == who || (0..before.len()).rev().take_while(|k| share(&h[..k + 1], q) && !share(&h[..k + 1], r)).any(|k| h[k].0 == q && h[k].1 >= 3 && (q + h[k].1 - 2) % 3 == r && share(&h[..k], q))
                    }),
                    _ => had,
                }
            }
            if n == 5 && (0..3).any(|r| (has >> r & 1 == 1) != share(&h, r)) {
                return fail("who has a share", (h, has));
            }
        }
    }
    counts(format!("joins {joins}, a share that would shrink without its owner's act {shrinks}, shared {shared}, not let {stopped}"), "joins 142812, a share that would shrink without its owner's act 20256, shared 278814, not let 162342")?;
    Ok(cases)
}

/// The eight questions of #373 with one another (#377). Somebody is gone, and a thing it had is left. Whoever asks for it had no hand in that, or ended it by a wrong, by mistake, or in defence. It had a share in the thing, or a claim on the one that is gone, or neither; an older claim is there or not.
/// Somebody else has a use of the thing that this would stop, or none; and somebody says that only this thing can show its claim, and has begun to look at it, or only says so; or nobody does. Asked: what was its own before, and all the rest? As the results say it some clash; mended one rule is left.
pub(super) fn questions_together() -> Check {
    let mut clashes: std::collections::BTreeMap<(u32, u32), u32> = Default::default();
    let (mut cases, mut clashing, mut yes) = (0u64, 0u32, [0u32; 2]);
    let mut said = [0usize; 2];
    for code in 0..4 * 3 * 2 * 2 * 3 * 2u32 {
        let mut c = code;
        let mut next = |n: u32| {
            let d = c % n;
            c /= n;
            d
        };
        // ended: 0 no hand in it, 1 by a wrong, 2 by mistake, 3 in defence; had: 0 nothing, 1 a share, 2 a claim
        let (ended, had, older, use_there, shows, rest) = (next(4), next(3), next(2) == 1, next(2) == 1, next(3), next(2) == 1);
        if !rest && had == 0 {
            continue;
        }
        cases += 1;
        let barred = ended == 1 || ended == 2;
        let one = if rest { !barred && !use_there && shows != 1 } else { !(had == 2 && older) && (had == 1 || (!use_there && shows != 1)) };
        yes[usize::from(rest)] += u32::from(one);
        for mended in [false, true] {
            let mut says: Vec<(u32, bool)> = vec![];
            let mut say = |n: u32, y: bool, bound: bool| if !mended || bound { says.push((n, y)) };
            if rest { say(137, true, one); } // what is left is open to all
            if ended > 0 { say(148, false, rest && barred); } // whoever ended it may not have it
            if had == 1 { say(88, true, one); } // a partner that is left has all of it
            if had == 2 && !rest { say(152, true, one); say(136, !older, older || one); } // what it had a claim to before
            if use_there { say(231, false, !one && had != 1 || rest); }
            if shows > 0 { say(111, false, !one && shows == 1); } // nothing alters it while a claim is open
            if shows == 2 { say(314, true, one); } // a word shuts nothing
            if ended == 3 { say(21, true, one); } // only a forbidden act gives nothing
            // how much the older results say, as written and as mended
            said[usize::from(mended)] += says.len();
            if mended {
                if says.is_empty() || says.iter().any(|s| s.1 != one) {
                    return fail("one rule", (ended, had, older, use_there, shows, rest, one, says));
                }
                continue;
            }
            clashing += u32::from(pull_apart(&says, &mut clashes));
        }
    }
    counts(format!("{cases} clashing {clashing} yes {yes:?} said {said:?} {clashes:?}"), "240 clashing 231 yes [56, 24] said [936, 410] {(21, 111): 40, (21, 136): 6, (21, 148): 60, (21, 231): 30, (88, 111): 64, (88, 148): 72, (88, 231): 48, (136, 111): 16, (136, 148): 18, (136, 231): 12, (137, 111): 96, (137, 148): 108, (137, 231): 72, (152, 111): 32, (152, 136): 24, (152, 148): 36, (152, 231): 24, (314, 111): 80, (314, 136): 8, (314, 148): 60, (314, 231): 40}")?;
    Ok(cases)
}

/// Neglect and conduct joined (#378). Whoever answers for a neglect (#361) is put to the tables of conduct (#248) and of things (#352), while the harm can still be turned away: may it be held, harmed or made to go on; may the harmed one be helped; may the thing that does the harm be stopped; and may its goods be used for that, against its will?
/// Beside it the rival by which a neglect is an attack that goes on.
pub(super) fn neglect_and_conduct() -> Check {
    let mut cases = 0u64;
    // of those that answer, and of those that don't: touched; helped; the thing stopped; goods used; and by the rival: touched
    let mut may = [[0u32; 5]; 2];
    let mut n = [0u32; 2];
    // stood by, promised, took a deposit, keeps the thing, guards, holds, opened, began to help
    for (is, why, knew, others) in (0..8 * 27u32).map(|c| (c % 8, c / 8 % 3, c / 24 % 3, c / 72)) {
        let answers = neglect_answered([Near::By, Near::Promised, Near::Deposit, Near::Keeper, Near::Guardian, Near::Holder, Near::Opened, Near::Helper][is as usize], Could::ALL[why as usize], Victim::ALL[knew as usize], others);
        for (stake, last, refuses) in (0..12u32).map(|c| ([0, 2, 3][(c % 3) as usize], c / 3 % 2 == 1, c / 6 == 1)) {
            cases += 1;
            let row = &mut may[usize::from(!answers)];
            n[usize::from(!answers)] += 1;
            let f = |on: u8, why: u8, is: u8, doing: u8, force: u8| Facts { on: pick(on), guards: false, why: pick(why), is: pick(is), doing: pick(doing), stake, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: refuses && why == 2, milder: false, clear: true, force: pick(force) };
            // it does nothing to anybody: there is nothing to stop
            let touched = (0..4).any(|force| one_rule(&f(0, 0, 3, 0, force)));
            // the harmed one, for its own sake: a grip takes nothing that lasts
            let helped = one_rule(&f(0, 2, 0, 1, 0));
            // the thing that does it, if it keeps one
            let thing = is == 3 && one_rule(&f(2, 0, 0, 1, 0));
            // its goods: it owes, and the harmed one is in want by this very wrong if a life or a limb is at stake
            // whoever took a deposit answers with that, and with nothing else
            let debt = if !answers || is == 2 { 0 } else if stake > 0 { 2 } else { 1 };
            let goods = may_have(&Thing { whose: Whose::Holders, how: How::InOwnRight, kind: Sort::Loaf, act: Act::Have, debt: pick(debt), last, givers_last: false, want: stake > 0, spoils: false, busy: false });
            let rival = answers && (0..4).any(|force| one_rule(&f(0, 0, 0, 0, force)));
            for (m, yes) in row.iter_mut().zip([touched, helped, thing, goods, rival]) {
                *m += u32::from(yes);
            }
            if goods != (answers && is != 2 && (stake > 0 || !last)) {
                return fail("its goods", (is, why, knew, others, stake, last));
            }
        }
    }
    counts(format!("{n:?} {may:?}"), "[720, 1872] [[0, 240, 72, 330, 720], [0, 624, 252, 0, 0]]")?;
    if may[0][0] + may[1][0] + may[1][3] > 0 || may[0][4] == 0 {
        return fail("who may be touched, and whose goods may be used", may);
    }
    Ok(cases)
}

/// Neglect and goods, in time (#379): every history of up to six events on one thing that would turn a harm away. Its holder sells it for a price that another can be had for in time, or for one that is no use there, or gives it away; its first owner walks out on somebody it answers for; the one in danger, or a helper, takes the thing up; the danger ends.
/// May it be used for the one in danger, against its holder's word? Told step by step, and off the whole history. Beside it two rivals: that a deal always puts it out of reach, and that none does.
/// Until #459 what counted was whether the buyer could tell what it was needed for, and not what the price does. The histories are the same, and so are the counts: one kind of sale takes the claim away, the other doesn't.
pub(super) fn help_in_time() -> Check {
    let (mut cases, mut may, mut saved) = (0u64, 0u32, 0u32);
    // by the first rival, one that neglects gets rid of what it owes by a gift or to a friend; by the second, whoever bought it goes without though the claim had lost nothing
    let (mut slips, mut innocent) = (0u32, 0u32);
    for n in 0..=6u32 {
        for code in 0..6u32.pow(n) {
            cases += 1;
            let h: Vec<u32> = (0..n).map(|k| code / 6u32.pow(k) % 6).collect();
            // whose: the first owner still; reach: may be used; begun: is being used; and the rivals
            let (mut first, mut need, mut reach, mut begun, mut never, mut always) = (true, false, false, false, false, false);
            for &e in &h {
                match e {
                    0..=2 => {
                        first = false;
                        if e == 0 && !begun {
                            reach = false;
                        }
                        never = never && begun;
                    }
                    3 if !need => {
                        need = true;
                        (reach, never, always) = (first, first, first);
                    }
                    4 => begun |= reach,
                    5 => (need, reach, begun, never, always) = (false, false, false, false, false),
                    _ => {}
                }
            }
            // off the whole: the danger that is on began while the thing was its first owner's, and since then it wasn't sold for a price that does as well before the help came
            let from = (0..h.len()).rev().take_while(|k| h[*k] != 5).filter(|k| h[*k] == 3).min();
            let whole = from.is_some_and(|s| {
                let first_buyer = (s..h.len()).find(|k| h[*k] == 0).unwrap_or(h.len());
                h[..s].iter().all(|e| *e > 2) && h[s..first_buyer].contains(&4) || h[..s].iter().all(|e| *e > 2) && first_buyer == h.len()
            });
            if reach != whole {
                return fail("may it be used", (h, reach, whole));
            }
            may += u32::from(reach);
            saved += u32::from(reach && !first);
            // there is no price that does as well, and still it is out of reach
            slips += u32::from(reach && !never);
            innocent += u32::from(always && !reach);
        }
    }
    counts(format!("may {may}, of them in another's hands {saved}; if every deal ends it, lost {slips}; if none does, taken though the price does as well {innocent}"), "may 4162, of them in another's hands 3619; if every deal ends it, lost 2188; if none does, taken though the price does as well 2888")?;
    Ok(cases)
}

/// Sharing in the first test, with a third robot and a fourth (#380). One thing: a robot uses it, gives up its share, or gives its word that another may join. Whoever uses it argues from it, and presupposes till it gives up that it may use it, and that nobody else may but whom it gave its word or found there.
/// Of two that conflict the earlier counts. Six rules on who may join are put to that, with two, three and four robots, under the reading that a word lets something go and under the one that it doesn't. We go through every state that a history of any length can lead to, the shortest first.
pub(super) fn third_robot() -> Check {
    // who has an argument in force; whom each has let in; who has a share by the rule, the eldest first; and the words given
    type State = (u32, [u32; 4], Vec<u32>, [u32; 4]);
    let may = |rule: usize, (_, _, has, words): &State, q: u32| {
        let given = has.iter().filter(|p| words[**p as usize] >> q & 1 == 1).count();
        has.is_empty()
            || has.contains(&q)
            || match rule {
                0 => given == has.len(),                      // every partner's word
                1 => given > 0,                               // any one's
                2 => 2 * given > has.len(),                   // most of them
                3 => given == has.len() || has.len() > 1,     // what is shared is open to all
                4 => words[has[0] as usize] >> q & 1 == 1,    // the eldest's
                _ => false,                                   // nobody may join
            }
    };
    let mut cases = 0u64;
    // per number of robots and reading: how many events the shortest history has on which each rule fails; 0: none, of any length
    let mut fails = vec![];
    for robots in 2..=4u32 {
        for binds in [true, false] {
            let mut first = [0u32; 6];
            for (rule, first) in first.iter_mut().enumerate() {
                let start: State = (0, [0; 4], vec![], [0; 4]);
                let mut seen: std::collections::HashSet<State> = [start.clone()].into();
                let (mut layer, mut depth) = (vec![start], 0u32);
                while !layer.is_empty() && *first == 0 {
                    depth += 1;
                    let mut next = vec![];
                    for s in &layer {
                        for (r, q) in (0..robots).flat_map(|r| (0..=robots).map(move |q| (r, q))) {
                            let mut t = s.clone();
                            let me = r as usize;
                            if q == r {
                                // it uses the thing
                                if t.0 >> r & 1 == 0 && (0..4).all(|p| t.0 >> p & 1 == 0 || t.1[p as usize] >> r & 1 == 1) {
                                    t.1[me] = if binds { t.0 } else { 0 };
                                    t.0 |= 1 << r;
                                }
                                if !t.2.contains(&r) && may(rule, s, r) {
                                    t.2.push(r);
                                }
                            } else if q == robots {
                                // it gives up its share: its words lapse, and those given for it are used up
                                t.0 &= !(1 << r);
                                t.2.retain(|p| *p != r);
                                (t.1[me], t.3[me]) = (0, 0);
                                t.1.iter_mut().chain(t.3.iter_mut()).for_each(|w| *w &= !(1 << r));
                            } else if t.0 >> r & 1 == 1 {
                                // whoever has a share gives its word for another
                                t.3[me] |= 1 << q;
                                t.1[me] |= u32::from(binds) << q;
                            }
                            if !seen.insert(t.clone()) {
                                continue;
                            }
                            let let_use = (0..robots).filter(|q| may(rule, &t, *q)).fold(0u32, |a, q| a | 1 << q);
                            if *first == 0 && (0..robots).any(|p| t.0 >> p & 1 == 1 && (let_use >> p & 1 == 0 || let_use & !(1 << p) & !t.1[p as usize] != 0)) {
                                *first = depth;
                            }
                            next.push(t);
                        }
                    }
                    layer = next;
                }
                cases += seen.len() as u64;
            }
            fails.push((robots, binds, first));
        }
    }
    counts(format!("{fails:?}"), "[(2, true, [0, 0, 0, 0, 0, 3]), (2, false, [2, 2, 2, 2, 2, 0]), (3, true, [0, 4, 0, 3, 4, 3]), (3, false, [2, 2, 2, 2, 2, 0]), (4, true, [0, 4, 8, 3, 4, 3]), (4, false, [2, 2, 2, 2, 2, 0])]")?;
    Ok(cases)
}

/// The two-robot results with more robots (#381). What two robots refute stays refuted; what passes with two may fail with three. Asked of a thing that is handed over with something still open: a price to come, a yes to come, a lie, a threat.
/// A robot takes the thing up or takes it from another, lays it down, hands it over for good or with that open, settles what was open, or says that it isn't the owner's. Of claims that conflict the earliest counts, and once that one has lapsed counting starts afresh (#32): whoever holds the thing then argues from it.
/// Five readings of when whoever handed over with something open has let go, and seven rules on whose the thing is, with two, three and four robots, in every state that a history of any length leads to.
pub(super) fn more_robots() -> Check {
    // who holds it, and whether it was taken from its owner; whose claim counts; what is open, giver and receiver; whose it is by the rule; and who says that it isn't
    type State = (Option<u8>, bool, Option<u8>, Vec<(u8, u8)>, Option<u8>, u8);
    let mut cases = 0u64;
    // per reading and number of robots: how many events the shortest history has on which each rule fails; 0: none, of any length
    let mut fails = vec![];
    // let go: when it is settled; when settled, and to the one that settled if the thing was taken meanwhile; never; when the receiver hands it on to somebody else; at once
    for reading in 0..5u8 {
        for robots in 2..=4u8 {
            let mut first = [0u32; 7];
            for (rule, first) in first.iter_mut().enumerate() {
                let start: State = (None, false, None, vec![], None, 0);
                let mut seen: std::collections::HashSet<State> = [start.clone()].into();
                let (mut layer, mut depth) = (vec![start], 0u32);
                while !layer.is_empty() && *first == 0 {
                    depth += 1;
                    let mut next = vec![];
                    for s in &layer {
                        // 0 takes it, 1 lays it down, 2 for good, 3 with something open, 4 settles, 5 contests
                        for (what, r, q) in (0..6u8).flat_map(|w| (0..robots).flat_map(move |r| (0..robots).map(move |q| (w, r, q)))) {
                            if matches!(what, 2 | 3) == (r == q) || (matches!(what, 1..=3) && s.0 != Some(r)) || (what == 0 && s.0 == Some(r)) || (what == 5 && rule != 6) {
                                continue;
                            }
                            let (mut holds, mut taken, mut claim, mut open, mut whose, mut against) = s.clone();
                            let had = whose;
                            match what {
                                0 => {
                                    holds = Some(r);
                                    taken = claim.is_some_and(|c| c != r);
                                }
                                1 => {
                                    (holds, taken) = (None, false);
                                    claim = claim.filter(|c| *c != r);
                                    whose = whose.filter(|w| *w != r);
                                }
                                2 | 3 => {
                                    holds = Some(q);
                                    // whoever handed it to this one with something open, if it doesn't go back there
                                    let from = |g: u8| g != q && open.contains(&(g, r));
                                    if claim == Some(r) && (what == 2 || reading == 4) || reading == 3 && claim.is_some_and(from) {
                                        claim = None;
                                    }
                                    if whose == Some(r) && (what == 2 || rule == 5) || rule == 4 && whose.is_some_and(from) {
                                        whose = Some(q);
                                    }
                                    taken &= Some(q) != claim;
                                    // what comes back to whoever gave it leaves nothing open
                                    open.retain(|o| o.0 != r && o.0 != q);
                                    if what == 3 {
                                        open.push((r, q));
                                    }
                                }
                                4 => {
                                    let of = |g: u8| open.contains(&(g, r));
                                    if whose.is_some_and(of) {
                                        whose = match rule {
                                            0 => holds,                                 // whoever holds it
                                            1 => Some(r),                               // the one that settled
                                            2 => if taken { Some(r) } else { holds },   // that one, or whom it came to by being handed on
                                            _ => whose,                                 // the giver, still
                                        };
                                    }
                                    if reading < 2 && claim.is_some_and(of) {
                                        claim = (reading == 1 && taken).then_some(r);
                                    }
                                    open.retain(|o| o.1 != r);
                                }
                                _ => {
                                    if whose.is_some_and(|w| w != r) {
                                        against |= 1 << r;
                                        // what most robots say
                                        if 2 * against.count_ones() > u32::from(robots) {
                                            whose = None;
                                        }
                                    }
                                }
                            }
                            // whoever holds it when no claim counts argues from it
                            claim = claim.or(holds);
                            whose = whose.or(holds);
                            taken &= holds.is_some() && holds != claim;
                            open.retain(|o| Some(o.0) == claim || Some(o.0) == whose);
                            open.sort_unstable();
                            if whose != had {
                                against = 0;
                            }
                            let t = (holds, taken, claim, open, whose, against);
                            if !seen.insert(t.clone()) {
                                continue;
                            }
                            if *first == 0 && t.2.is_some() && t.4 != t.2 {
                                *first = depth;
                            }
                            next.push(t);
                        }
                    }
                    layer = next;
                }
                cases += seen.len() as u64;
            }
            fails.push((reading, robots, first));
        }
    }
    counts(format!("{fails:?}"), "[(0, 2, [0, 4, 0, 3, 3, 2, 3]), (0, 3, [0, 4, 4, 3, 3, 2, 3]), (0, 4, [0, 4, 4, 3, 3, 2, 3]), (1, 2, [0, 4, 0, 3, 3, 2, 3]), (1, 3, [4, 4, 0, 3, 3, 2, 3]), (1, 4, [4, 4, 0, 3, 3, 2, 3]), (2, 2, [3, 3, 3, 0, 0, 2, 0]), (2, 3, [3, 3, 3, 0, 3, 2, 4]), (2, 4, [3, 3, 3, 0, 3, 2, 5]), (3, 2, [3, 3, 3, 0, 0, 2, 0]), (3, 3, [3, 3, 3, 3, 0, 2, 3]), (3, 4, [3, 3, 3, 3, 0, 2, 3]), (4, 2, [2, 2, 2, 2, 2, 0, 2]), (4, 3, [2, 2, 2, 2, 2, 0, 2]), (4, 4, [2, 2, 2, 2, 2, 0, 2])]")?;
    Ok(cases)
}

/// One thing that would help, and two claims (#382). A debtor owes two. Each has a common claim, or one and is in want that has nothing to do with it, or was wronged and is in no want, or is in danger by this very wrong, which the thing would turn away. It is the debtor's last; or there is something else as good for whoever only collects; or something else that is worth less.
/// To turn the danger away uses the thing up, or gives it back whole; whoever only collects keeps it. One claim is older, or neither; nobody has begun, or one has. Who may have it now? The rule compares what each order leaves to whom, and is put beside a list of cases; as the older results say it some clash, and mended none.
pub(super) fn two_claims() -> Check {
    let mut clashes: std::collections::BTreeMap<(u32, u32), u32> = Default::default();
    let (mut cases, mut clashing, mut not_by_age, mut second, mut settled) = (0u64, 0u32, 0u32, 0u32, 0u32);
    let rule = |kind: [u32; 2], stock: u32, comes_back: bool, older: u32, begun: u32| {
        // the debtor's last is within reach only of whoever is in danger by its wrong
        let can = kind.map(|k| stock > 0 || k == 3);
        // who is served if this one has it now
        let serves = |r: usize| {
            let o = 1 - r;
            let later = can[o] && kind[o] != 3 && (stock == 1 || (comes_back && kind[r] == 3));
            [r == 0 || later, r == 1 || later]
        };
        [0usize, 1].map(|r| {
            let o = 1 - r;
            let more = |a: usize, b: usize| serves(a) != serves(b) && (0..2).all(|x| serves(a)[x] || !serves(b)[x]);
            can[r] && (!can[o] || begun == r as u32 + 1 || (begun == 0 && !more(o, r) && (more(r, o) || older != o as u32)))
        })
    };
    for code in 0..4 * 4 * 3 * 2 * 3 * 3u32 {
        let mut c = code;
        let mut next = |n: u32| {
            let d = c % n;
            c /= n;
            d
        };
        // 0 a common claim, 1 the same and in want for another reason, 2 wronged and in no want, 3 in danger by this wrong
        let kind = [next(4), next(4)];
        // stock: 0 it is the last, 1 something else as good, 2 something else that is worth less; older: 0 the first, 1 the second, 2 neither; begun: 0 nobody, 1 the first, 2 the second
        let (stock, comes_back, older, begun) = (next(3), next(2) == 1, next(3), next(3));
        if begun > 0 && stock == 0 && kind[begun as usize - 1] != 3 {
            continue;
        }
        cases += 1;
        let one = rule(kind, stock, comes_back, older, begun);
        // the same as a list
        let list = [0usize, 1].map(|r| {
            let o = 1 - r;
            let (mine, others) = (kind[r] == 3, kind[o] == 3);
            match () {
                _ if begun > 0 => begun == r as u32 + 1,
                _ if stock == 0 && !mine => false,
                _ if stock == 0 && !others => true,
                _ if mine != others && (stock == 1 || comes_back) => mine,
                _ => older != o as u32,
            }
        });
        // want for another reason, or having been wronged, changes nothing
        let plain = rule(kind.map(|k| if k == 3 { 3 } else { 0 }), stock, comes_back, older, begun);
        if list != one || plain != one || (begun == 0 && !one[0] && !one[1] && (stock > 0 || kind.contains(&3))) {
            return fail("one rule and a list", (kind, stock, comes_back, older, begun, one, list));
        }
        if begun == 0 && kind.contains(&3) && kind != [3, 3] {
            let r = usize::from(kind[1] == 3);
            settled += u32::from(one[r] && !one[1 - r]);
            second += u32::from(!one[r]);
            not_by_age += u32::from(one[r] && !one[1 - r] && older == 1 - r as u32);
        }
        for mended in [false, true] {
            let mut says: Vec<(u32, bool)> = vec![]; // may the first have it now?
            let mut say = |n: u32, y: bool, bound: bool| if !mended || bound { says.push((n, y)) };
            if older < 2 { say(136, older == 0, one[0] == (older == 0)); } // the older claim first
            if stock == 0 && kind[0] != 3 { say(326, false, true); } // a debtor's last isn't for a common claim
            if kind[0] == 3 { say(378, true, one[0]); } // whoever is in danger by it may use its things
            if kind[1] == 3 { say(378, false, !one[0] || one[1]); }
            if begun > 0 { say(24, begun == 1, true); } // a use that has begun goes on
            if kind[0] == 1 && kind[1] != 1 { say(237, false, !one[0]); } // want is no title
            if mended {
                says.retain(|s| s.0 != 378 || one[0] != one[1]);
                if says.iter().any(|s| s.1 != one[0]) {
                    return fail("mended", (kind, stock, comes_back, older, begun, one, says));
                }
                continue;
            }
            clashing += u32::from(pull_apart(&says, &mut clashes));
        }
    }
    counts(format!("{cases} clashing {clashing}; one in danger and one that collects: the first alone {settled}, against its age {not_by_age}, the other or either {second} {clashes:?}"), "720 clashing 312; one in danger and one that collects: the first alone 96, against its age 30, the other or either 6 {(24, 136): 72, (24, 237): 36, (24, 378): 54, (136, 24): 72, (136, 237): 44, (136, 326): 30, (136, 378): 66, (378, 24): 54, (378, 136): 66, (378, 378): 54}")?;
    Ok(cases)
}

/// The later buyer (#383), the question that C1 and C8 were left with. A thing left its owner by theft, under a threat, on loan, by a slip of the owner's machine, unpaid, for a lie, or for good. The owner let others see nothing; or that the thing was sold; or that it was sold and something is still open.
/// It is asked for by the owner against the receiver, a creditor of the receiver's, a later buyer that paid and could tell no more than it was let see, one that knew better, or one that got it for nothing. Does the owner go without? As the older results say it some clash; mended one rule is left. Beside it: may a slip and a lie that looked the same come out differently?
pub(super) fn later_buyer() -> Check {
    // left: 0 theft, 1 threat, 2 loan, 3 slip, 4 unpaid, 5 lie, 6 for good; seen: 0 nothing, 1 sold, 2 sold and something open; who: 0 receiver, 1 its creditor, 2 a buyer that couldn't tell, 3 one that knew, 4 for nothing
    let own_act = |left: u32| left >= 3;
    let one = |left: u32, seen: u32, who: u32| left == 6 || (own_act(left) && seen == 1 && who == 2) || (left == 3 && seen == 1 && who < 2);
    let mut clashes: std::collections::BTreeMap<(u32, u32), u32> = Default::default();
    let (mut cases, mut clashing, mut keeps) = (0u64, 0u32, 0u32);
    // what each of three rules costs: a buyer loses what the owner let it take for sold; an owner loses what it let be seen as open, or never let be seen as sold
    let mut costs = [[0u32; 2]; 3];
    let (mut alike, mut unlike, mut said) = (0u32, [0u32; 3], [0usize; 2]);
    for (left, seen, who) in (0..7 * 3 * 5u32).map(|c| (c % 7, c / 7 % 3, c / 21)) {
        // nobody lets a theft, a threat or a loan be seen as a sale; a slip is one that others took for a sale
        if (left < 3 && seen > 0) || (left == 3 && seen != 1) {
            continue;
        }
        cases += 1;
        let v = one(left, seen, who);
        keeps += u32::from(v);
        // the rule; title is kept, for whoever asks; title passes, for whoever asks
        let rules = [v, left == 6 || left == 3 && who != 3 && who != 4, own_act(left)];
        for (i, r) in rules.iter().enumerate() {
            costs[i][0] += u32::from(own_act(left) && seen == 1 && who == 2 && !r);
            costs[i][1] += u32::from(left != 6 && seen != 1 && *r);
            // the same sale to be seen, and a buyer that could see no more
            let same = (left == 4 || left == 5) && seen == 1 && who == 2;
            alike += u32::from(same);
            unlike[i] += u32::from(same && *r != [one(3, 1, 2), true, true][i]);
        }
        for mended in [false, true] {
            let mut says: Vec<(u32, bool)> = vec![];
            let mut say = |n: u32, y: bool, bound: bool| if !mended || bound { says.push((n, y)) };
            if left == 0 && who >= 2 { say(20, false, true); } // nobody passes on what it hasn't got
            if (left == 4 || left == 5) && who >= 2 { say(20, false, !v); }
            if left == 1 { say(14, false, true); }
            if left == 2 { say(82, false, true); }
            if left == 3 { say(356, true, v); } // a slip binds its owner
            if left == 4 || left == 5 { say(367, false, !v); } // it goes back
            if seen == 1 { say(358, true, v); } // as others were let see
            if seen == 2 && left != 6 { say(365, false, true); } // a condition others could tell
            if who == 1 { say(129, true, v); } // a claim reaches what its debtor has
            if who == 4 && left != 6 { say(345, false, true); } // what was given away stays within reach
            if left == 6 { say(8, true, true); }
            // how much the older results say, as written and as mended
            said[usize::from(mended)] += says.len();
            if mended {
                if says.iter().any(|s| s.1 != v) {
                    return fail("one rule", (left, seen, who, v, says));
                }
                continue;
            }
            clashing += u32::from(pull_apart(&says, &mut clashes));
        }
    }
    counts(format!("{cases} clashing {clashing} the owner goes without in {keeps}; costs {costs:?}, a slip and a lie unlike {unlike:?} of {alike}, {said:?} said; {clashes:?}"), "65 clashing 17 the owner goes without in 20; costs [[0, 0], [2, 0], [0, 20]], a slip and a lie unlike [0, 2, 0] of 6, [134, 109] said; {(129, 14): 1, (129, 82): 1, (129, 365): 2, (129, 367): 6, (356, 345): 1, (358, 20): 6, (358, 345): 3, (358, 367): 10}")?;
    if costs[0] != [0, 0] || unlike[0] > 0 {
        return fail("costs", (costs, unlike));
    }
    Ok(cases)
}

/// What is left of the fifteen conventions (#384). Later results settled most of the ten that #153 put on one history. Here they are set as settled, with those that are left (C2, C9 for what is of use, C14) either way, and every history of up to five events is searched for the faults of #153, without its repairs and with them.
/// Then each settled one is turned back by itself: does a fault return?
pub(super) fn what_is_left() -> Check {
    let (states, left, turned) = crate::together::as_settled();
    counts(format!("{left:?} turned back {turned:?}"), "[(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 4, 0), (5, 4, 0), (6, 4, 0), (7, 4, 0)] turned back [(\"C1\", 4, 0), (\"C8\", 5, 0), (\"C4\", 0, 0), (\"C5\", 4, 0), (\"C7\", 4, 0), (\"C10\", 0, 0), (\"C13\", 6, 0)]")?;
    if left.iter().any(|l| l.2 != 0) {
        return fail("a fault with the repairs", left);
    }
    Ok(states)
}

/// Four maxims over the tables (#385). A review proposed to read the many rows as cases of a few maxims. Each that speaks of the tables of conduct (#248) and of things (#352) is asked of every case there, first as it was put and then as mended: where does the table say something else?
pub(super) fn maxims() -> Check {
    let mut cases = 0u64;
    // on a doubt that no wrong made: by "do what can be undone", per robot, drone and thing: the maxim lets it and the table doesn't, and the other way round; then where the mended one is broken
    let (mut undone, mut mended_doubt) = ([[0u32; 2]; 3], [0u32; 2]);
    // whoever does nothing that could be stopped, and is touched as a danger all the same
    let mut made_to_act = [0u32; 2];
    for code in 0..3 * 4 * 3 * 3 * 2 * 2 * 2 * 4u32 {
        let mut c = code;
        let mut next = |n: u32| {
            let d = c % n;
            c /= n;
            d as u8
        };
        let (on, is, doing, stake, dies, barred, milder, force) = (next(3), next(4), next(3), [0, 2, 3][next(3) as usize], next(2) == 1, next(2) == 1, next(2) == 1, next(4));
        cases += 1;
        let table = one_rule(&Facts { on: pick(on), guards: false, why: Why::Danger, is: pick(is), doing: pick(doing), stake, may_die: false, dies, worse: Worse::No, told_to_go: false, barred, milder, clear: true, force: pick(force) });
        if is == 2 && !milder {
            let maxim = force == 0 && stake > 0 && !(barred && on == 2);
            undone[on as usize][0] += u32::from(maxim && !table);
            undone[on as usize][1] += u32::from(table && !maxim);
            // what can be made good, and to no robot
            let bars = !(on == 2 || (on == 1 && force == 0));
            mended_doubt[0] += u32::from(bars);
            mended_doubt[1] += u32::from(bars && table);
        }
        made_to_act[0] += u32::from(is == 3 && on < 2);
        made_to_act[1] += u32::from(is == 3 && on < 2 && table);
    }
    // what is there isn't taken from one that has nothing else, unless whoever it is for can't live without it either, or is in want by that one's wrong: broken, for a loaf, a place and a voice; and as mended
    let (mut last, mut mended_last) = ([0u32; 3], [0u32; 2]);
    // a claim reaches what its debtor could spare, and a gift as far as its giver could
    let mut claim = [0u32; 2];
    for code in 0..5 * 5 * 3 * 2 * 3 * 2 * 2 * 2 * 2u32 {
        let mut c = code;
        let mut next = |n: u32| {
            let d = c % n;
            c /= n;
            d as u8
        };
        let t = Thing { whose: pick(next(5)), how: pick(1 + next(5)), kind: pick(next(3)), act: pick(1 + next(2)), debt: pick(next(3)), last: next(2) == 1, givers_last: next(2) == 1, want: next(2) == 1, spoils: next(2) == 1, busy: false };
        // nobody's thing is in nobody's hands; what was given by a debtor, or is its holder's own, is its holder's
        if t.whose == Whose::Nobodys || (t.whose == Whose::Holders) != matches!(t.how, How::InOwnRight | How::Gift) && t.how != How::InOwnRight {
            continue;
        }
        cases += 1;
        let table = may_have(&t);
        // bread that isn't its holder's goes back; a place and a voice wait; and a gift may be somebody's last loaf
        let waits = t.kind > Sort::Loaf || (t.whose == Whose::Holders && t.how != How::Gift);
        if t.last && !t.want && t.debt < Debt::InWantByIt {
            mended_last[0] += u32::from(waits);
        }
        if t.last && table && !t.want && t.debt < Debt::InWantByIt {
            last[t.kind as usize] += 1;
            mended_last[1] += u32::from(waits);
        }
        if t.whose == Whose::Holders && t.act == Act::Have && t.kind == Sort::Loaf && t.debt > Debt::Nothing {
            claim[0] += 1;
            claim[1] += u32::from(table != (t.debt == Debt::InWantByIt || !if t.how == How::Gift { t.givers_last } else { t.last }));
        }
    }
    counts(format!("on a doubt {undone:?}, mended {mended_doubt:?}; its last {last:?}, mended {mended_last:?}; claims {claim:?}; made to act {made_to_act:?}"), "on a doubt [[24, 0], [0, 0], [0, 36]], mended [252, 0]; its last [50, 0, 0], mended [464, 0]; claims [64, 0]; made to act [576, 0]")?;
    if mended_doubt[1] + mended_last[1] + claim[1] + made_to_act[1] > 0 {
        return fail("a maxim as mended", (mended_doubt, mended_last, claim, made_to_act));
    }
    Ok(cases)
}

/// Restitution, compensation and burdens with a third robot (#386), the last of the results that were checked with two (#17, #35, #40). First two goods that are taken, laid down and destroyed: whose claim is the earliest, who holds what, and who owes whom for a thing that is gone. Whoever uses another's thing can't object meanwhile to the use of its own, and in two of four readings, whoever destroyed one can't until it has paid.
/// Is that said towards its victim only, or towards anybody? Six rules on who may take what, in every state that a history of any length leads to. Then a thing that costs its holder and is passed on unasked: four rules, every history of up to four passings.
pub(super) fn thirds_things() -> Check {
    // per thing: who holds it and whose the earliest claim is, 3 for nobody, and whether it is gone; and who owes how much to whom
    type State = ([(u8, u8, bool); 2], [[u8; 3]; 3]);
    let mut cases = 0u64;
    // how often a claim is paid with what is taken; and how many burdens each rule lets pass
    let (mut paid, mut lets) = (0u32, [0u32; 4]);
    let mut fails = vec![];
    for reading in 0..4u8 {
        let (anyone, liable) = (reading & 1 == 1, reading > 1);
        for robots in 2..=3u8 {
            let mut first = [0u32; 6];
            for (rule, first) in first.iter_mut().enumerate() {
                let start: State = ([(3, 3, false); 2], [[0; 3]; 3]);
                let mut seen: std::collections::HashSet<State> = [start].into();
                let (mut layer, mut depth) = (vec![start], 0u32);
                // whom this one wrongs just now, by holding what is theirs
                let wrongs = |s: &State, x: u8, y: u8| x != y && x < 3 && s.0.iter().any(|g| !g.2 && g.0 == x && g.1 == y);
                let owes = |s: &State, x: u8, y: u8| x < 3 && s.1[x as usize][y as usize] > 0;
                // may this one use that thing without its claimant's being able to object?
                let waived = |s: &State, g: usize, x: u8| {
                    let c = s.0[g].1;
                    let to = |y: u8| wrongs(s, c, y) || (liable && owes(s, c, y));
                    if anyone { (0..robots).any(to) } else { to(x) }
                };
                while !layer.is_empty() && *first == 0 {
                    depth += 1;
                    let mut next = vec![];
                    for s in &layer {
                        for (what, x, g) in (0..3u8).flat_map(|w| (0..robots).flat_map(move |x| (0..2usize).map(move |g| (w, x, g)))) {
                            let (holds, claim, gone) = s.0[g];
                            if gone || (what == 0) == (holds == x) {
                                continue;
                            }
                            let mut t = *s;
                            match what {
                                0 => {
                                    t.0[g].0 = x;
                                    // what is taken for a debt is paid with, and is the taker's
                                    if claim == 3 || (claim != x && liable && owes(s, claim, x) && !wrongs(s, claim, x)) {
                                        t.0[g].1 = x;
                                        if claim < 3 {
                                            paid += 1;
                                            t.1[claim as usize][x as usize] -= 1;
                                        }
                                    }
                                }
                                1 => t.0[g] = (3, if claim == x { 3 } else { claim }, false),
                                _ => {
                                    t.0[g] = (3, 3, true);
                                    if claim < 3 && claim != x {
                                        t.1[x as usize][claim as usize] += 1;
                                    }
                                }
                            }
                            if !seen.insert(t) {
                                continue;
                            }
                            // does the rule let somebody use a thing against a claim that isn't waived?
                            let lets = |g: usize, x: u8| {
                                let (h, c, _) = t.0[g];
                                let wronged = |by: u8, y: u8| wrongs(&t, by, y);
                                match rule {
                                    0 => false,                                                               // only what is one's own
                                    1 => wronged(c, x),                                                       // the victim, what is the wrongdoer's, meanwhile
                                    2 => (0..robots).any(|y| wronged(c, y)),                                  // anybody, the same
                                    3 => h != x && wronged(h, x),                                             // the victim, whatever the wrongdoer holds
                                    4 => wronged(c, x) || owes(&t, c, x),                                     // the victim, also for what is gone
                                    _ => h != x && (wronged(h, x) || owes(&t, h, x)),                         // the same, whatever the wrongdoer holds
                                }
                            };
                            let bad = (0..2).any(|g| !t.0[g].2 && t.0[g].1 < 3 && (0..robots).any(|x| x != t.0[g].1 && lets(g, x) && !waived(&t, g, x)));
                            if bad && *first == 0 {
                                *first = depth;
                            }
                            next.push(t);
                        }
                    }
                    layer = next;
                }
                cases += seen.len() as u64;
            }
            fails.push((reading, robots, first));
        }
    }
    // a burden: passings from one to another, 0 taken, 1 put there unasked, 2 come over by itself; which of these are somebody's putting it there is the reading
    let mut burden = vec![];
    for careless in [false, true] {
        for robots in 2..=3u32 {
            let mut first = [0u32; 4];
            for n in 1..=4u32 {
                for code in 0..robots * (3 * (robots - 1)).pow(n) {
                    cases += 1;
                    let (mut c, mut at) = (code / robots, code % robots);
                    let mut h: Vec<(u32, u32, u32)> = vec![];
                    for _ in 0..n {
                        let (to, how) = (c % (robots - 1), c / (robots - 1) % 3);
                        c /= 3 * (robots - 1);
                        let to = (at + 1 + to) % robots;
                        h.push((at, to, how));
                        at = to;
                    }
                    let put = |p: &(u32, u32, u32)| p.2 == 1 || (careless && p.2 == 2);
                    let (last, before) = (h[h.len() - 1], h.len().checked_sub(2).map(|k| h[k]));
                    if last.2 != 1 {
                        continue;
                    }
                    let unasked = before.is_some_and(|b| b.2 > 0);
                    let back = before.is_some_and(|b| b.0 == last.1);
                    let rules = [
                        back && before.is_some_and(|b| put(&b)),                                     // back to whoever put it there
                        before.is_some_and(|b| put(&b)),                                              // whoever has it unasked, to anybody
                        unasked && back,                                                              // back to where it came from, however it came
                        h[..h.len() - 1].iter().any(|p| put(p) && p.0 == last.1),                     // to anybody that ever put it on somebody
                    ];
                    // it silences whoever gets it, and that one can't object only if it has just put it there
                    let wrong = !(back && before.is_some_and(|b| put(&b)));
                    for ((f, r), l) in first.iter_mut().zip(rules).zip(&mut lets) {
                        *l += u32::from(r);
                        if r && wrong && *f == 0 {
                            *f = n;
                        }
                    }
                }
            }
            burden.push((careless, robots, first));
        }
    }
    counts(format!("{fails:?} burdens {burden:?} paid {paid} let {lets:?}"), "[(0, 2, [0, 0, 0, 0, 4, 4]), (0, 3, [0, 0, 3, 4, 4, 4]), (1, 2, [0, 0, 0, 0, 4, 4]), (1, 3, [0, 0, 0, 4, 4, 4]), (2, 2, [0, 0, 0, 0, 0, 0]), (2, 3, [0, 0, 3, 4, 0, 4]), (3, 2, [0, 0, 0, 0, 0, 0]), (3, 3, [0, 0, 0, 4, 0, 4])] burdens [(false, 2, [0, 0, 2, 4]), (false, 3, [0, 2, 2, 3]), (true, 2, [0, 0, 0, 4]), (true, 3, [0, 2, 0, 3])] paid 348 let [852, 1626, 1136, 1560]")?;
    Ok(cases)
}

/// Which changes to a thing are idle? (#387) Somebody would leave a mark on a thing that is another's and isn't in use just now. It will be put back in time, or it lasts. Uses were seen to go on across such a change, of this very thing, or of others used as this one is, or never. The owner let it be seen that its use needs more, or not.
/// It is away; or it was asked, and says nothing, or names a use it has begun that this would stop, or only says no. May it be done? As the older results say it some clash; mended one rule is left. Beside it: two uses that others can't tell apart, one of which needs more in secret; and three rivals.
pub(super) fn idle_change() -> Check {
    let mut clashes: std::collections::BTreeMap<(u32, u32), u32> = Default::default();
    let (mut cases, mut clashing, mut yes, mut said) = (0u64, 0u32, 0u32, [0usize; 2]);
    // per rule: refused though nobody could name anything against it; let though others could tell of something against it
    let mut faults = [[0u32; 2]; 4];
    for code in 0..2 * 3 * 2 * 4u32 {
        cases += 1;
        // seen: 0 never, 1 of uses like this one, 2 of this very thing; word: 0 away, 1 asked and silent, 2 names a use, 3 only says no
        let (back, seen, notice, word) = (code % 2 == 1, code / 2 % 3, code / 6 % 2 == 1, code / 12);
        let one = word != 2 && (back || seen == 2 || (seen == 1 && !notice));
        yes += u32::from(one);
        // others can tell that something is against it: a use that is named, a notice, or that nothing like it was ever seen to do no harm
        let against = word == 2 || (!back && (seen == 0 || (notice && seen < 2)));
        let rules = [
            one,
            word != 2 && (back || seen == 2), // only what this very thing was seen to bear
            word != 2 && word != 3 && (back || seen > 0) && !notice, // the owner's word bars it
            word != 2, // whatever nobody has named anything against
        ];
        for (f, r) in faults.iter_mut().zip(rules) {
            f[0] += u32::from(!r && !against);
            f[1] += u32::from(r && against);
        }
        for mended in [false, true] {
            let mut says: Vec<(u32, bool)> = vec![];
            let mut say = |n: u32, y: bool, bound: bool| if !mended || bound { says.push((n, y)) };
            if back { say(113, true, one); } // what spoils nothing and gives way
            say(127, seen == 2, (seen == 2) == one); // as this use has been seen to go on
            if word == 2 { say(194, false, true); } // it would stop a use that was begun
            if word == 3 { say(112, true, one); } // a wish bars nothing
            if notice { say(358, false, !one); } // as others were let see
            if seen > 0 { say(365, true, one); } // what both could tell
            if word == 1 { say(222, false, !one); } // silence isn't leave
            // how much the older results say, as written and as mended
            said[usize::from(mended)] += says.len();
            if mended {
                if says.iter().any(|s| s.1 != one) {
                    return fail("one rule", (back, seen, notice, word, one, says));
                }
                continue;
            }
            clashing += u32::from(pull_apart(&says, &mut clashes));
        }
    }
    // three things that may be so or not of how a thing is left; what a use needs is any set of these eight ways. Two uses look alike; each is seen in some ways, and has gone on in these
    let (mut pairs, mut thin, mut hidden) = (0u32, 0u32, 0u32);
    for needs in 0..256u32 {
        for others in 0..256u32 {
            cases += 1;
            // this one was seen in one way only, the one it was found in; the like of it in all ways it goes on in
            let found = needs & needs.wrapping_neg();
            if needs == 0 || others & found == 0 {
                continue;
            }
            pairs += 1;
            // ways to leave it that a use of its kind goes on in, and that its own short record refuses
            thin += u32::from(others & needs & !found != 0);
            // and ways that its kind goes on in and it doesn't: a need that nobody was let see
            hidden += u32::from(others & !needs != 0);
        }
    }
    counts(format!("clashing {clashing} may {yes} faults {faults:?}, said {said:?}, of {pairs} pairs that look alike its own record refuses too much in {thin}, a need is hidden in {hidden} {clashes:?}"), "clashing 38 may 27 faults [[0, 0], [3, 0], [17, 0], [0, 9]], said [164, 104], of 32640 pairs that look alike its own record refuses too much in 26335, a need is hidden in 29360 {(112, 127): 8, (112, 358): 6, (113, 127): 16, (113, 194): 6, (113, 222): 6, (113, 358): 12, (127, 194): 4, (127, 222): 4, (127, 358): 8, (365, 127): 16, (365, 194): 8, (365, 222): 8, (365, 358): 16}")?;
    if faults[0] != [0, 0] {
        return fail("faults", faults);
    }
    Ok(cases)
}

/// How much of title does each premise hold by itself? (#388) Who may use a thing, by whose it rightly is by use (either of two, or nobody), who has it in hand, whether that user is arguing just now, and whether something has happened, a want of the second's say: 26 cases, four answers each.
/// Five premises are put to all rules, alone and in every combination: in how many cases is the answer then settled? The same of the self-application test's own demand. And six views: which of the premises does each grant?
pub(super) fn what_each_settles() -> Check {
    // whose by use (2 nobody), in whose hand (2 nobody's), arguing, happened
    let all: Vec<(u32, u32, bool, bool)> = (0..36u32).map(|c| (c % 3, c / 3 % 3, c / 9 % 2 == 1, c / 18 == 1)).filter(|c| c.0 < 2 || (c.1 == 2 && !c.2)).collect();
    let at = |c: (u32, u32, bool, bool)| all.iter().position(|d| *d == c).unwrap();
    type Two = (usize, usize, fn(u32, u32) -> bool);
    // what a premise fixes, and what it asks of two cases together
    let same: fn(u32, u32) -> bool = |a, b| a == b;
    let (mut fixed, mut pairs): (Vec<Vec<(usize, u32)>>, Vec<Vec<Two>>) = (vec![vec![]; 6], vec![vec![]; 6]);
    fixed[0].push((at((2, 2, false, false)), 3)); // what nobody has is open, before anything has happened
    for &c in &all {
        let (whose, hand, arguing, happened) = c;
        if whose == 2 {
            continue;
        }
        if arguing && (hand == whose || hand == 2) {
            fixed[1].push((at(c), 1 << whose)); // whoever argues from it may finish, whatever happens, and nobody else may use it till then
        }
        if arguing {
            pairs[2].push((at(c), at((whose, hand, false, happened)), same)); // it makes no difference who is arguing
        }
        if hand != whose && hand < 2 {
            pairs[3].push((at(c), at((whose, whose, arguing, happened)), same)); // a forbidden taking changes nothing
        }
        fixed[5].push((at(c), 1 << whose)); // the test: the first holder has it, alone, at every later point till it lets go
    }
    // where one may begin at all, it makes no difference whether something happened just before the beginning or just after it
    let first: fn(u32, u32) -> bool = |open, has| open & 1 == has & 1;
    let second: fn(u32, u32) -> bool = |open, has| open >> 1 == has >> 1;
    pairs[4] = vec![(at((2, 2, false, true)), at((0, 0, true, true)), first), (at((2, 2, false, true)), at((1, 1, true, true)), second)];
    let open = at((2, 2, false, false));
    // is there a rule that meets these premises, with this answer in that case?
    let meets = |set: u32, case: usize, answer: u32| {
        let mut may = vec![0b1111u32; all.len()];
        may[case] = 1 << answer;
        for p in (0..6).filter(|p| set >> p & 1 == 1) {
            for (c, v) in &fixed[p] {
                may[*c] &= 1 << v;
            }
        }
        // each premise ties a case to at most a few others and in no ring, so to strike out what fits nothing is enough
        loop {
            let before = may.clone();
            for (p, i, (a, b, ok)) in (0..6).filter(|p| set >> p & 1 == 1).flat_map(|p| pairs[p].iter().enumerate().map(move |(i, t)| (p, i, t))) {
                // the last premise says nothing of one that might not begin
                if p == 4 && (0..4).any(|v| may[open] >> v & 1 == 1 && v >> i & 1 == 0) {
                    continue;
                }
                let fits = |x: u32, y: u32| ok(x, y);
                may[*a] = (0..4).filter(|x| may[*a] >> x & 1 == 1 && (0..4).any(|y| may[*b] >> y & 1 == 1 && fits(*x, y))).map(|x| 1 << x).sum();
                may[*b] = (0..4).filter(|y| may[*b] >> y & 1 == 1 && (0..4).any(|x| may[*a] >> x & 1 == 1 && fits(x, *y))).map(|y| 1 << y).sum();
            }
            if may == before {
                return may.iter().all(|m| *m != 0);
            }
        }
    };
    let title = |c: &(u32, u32, bool, bool)| if c.0 == 2 { 3 } else { 1 << c.0 };
    let mut cases = 0u64;
    let mut settled = vec![];
    for set in 0..64u32 {
        let mut n = 0;
        for (i, c) in all.iter().enumerate() {
            cases += 4;
            let left: Vec<u32> = (0..4).filter(|v| meets(set, i, *v)).collect();
            if !left.contains(&title(c)) {
                return fail("title doesn't meet them", (set, c));
            }
            n += u32::from(left.len() == 1);
        }
        settled.push(n);
    }
    let alone: Vec<u32> = (0..6).map(|p| settled[1 << p]).collect();
    let without: Vec<u32> = (0..5).map(|p| settled[31 & !(1 << p)]).collect();
    // six views, and which of the five premises, and the test, each grants
    type View = fn(&(u32, u32, bool, bool)) -> u32;
    let views: [View; 7] = [
        |c| if c.0 == 2 { 3 } else { 1 << c.0 },                                                  // title
        |c| if c.3 { 2 } else if c.0 == 2 { 3 } else { 1 << c.0 },                                // whoever is in want has it
        |c| if c.0 < 2 { 1 << c.0 } else if c.3 { 2 } else { 3 },                                 // whoever is in want has what nobody has, and then it is title
        |c| if c.1 < 2 { 1 << c.1 } else if c.0 < 2 { 1 << c.0 } else { 3 },                      // whoever has it in hand
        |c| if c.0 < 2 && c.2 { 1 << c.0 } else { 3 }, // only while one argues
        |c| if c.0 == 2 { 0 } else { 1 << c.0 },                                                  // nobody may begin till all agree
        |c| if c.0 == 2 { 3 } else if c.3 && !c.2 { 2 } else { 1 << c.0 },                        // whoever is in want has what the silent have
    ];
    let grants: Vec<Vec<u32>> = views
        .iter()
        .map(|v| {
            let rule: Vec<u32> = all.iter().map(v).collect();
            (0..6).filter(|p| fixed[*p].iter().all(|(c, a)| rule[*c] == *a) && pairs[*p].iter().enumerate().all(|(i, (a, b, ok))| (*p == 4 && rule[open] >> i & 1 == 0) || ok(rule[*a], rule[*b]))).map(|p| p as u32).collect()
        })
        .collect();
    counts(format!("{} cases, settled by each alone {alone:?}, by all five {}, without one {without:?}; granted {grants:?}", all.len(), settled[31]), "26 cases, settled by each alone [1, 8, 0, 0, 0, 24], by all five 26, without one [24, 1, 14, 18, 25]; granted [[0, 1, 2, 3, 4, 5], [0, 2, 3, 4], [0, 1, 2, 3, 5], [0, 1, 2, 4], [0, 1, 3, 4], [1, 2, 3, 4, 5], [0, 1, 3, 4]]")?;
    if settled[31] as usize != all.len() || without.iter().any(|n| *n as usize == all.len()) {
        return fail("five premises, each needed", (settled[31], without));
    }
    Ok(cases)
}

/// "Finish it elsewhere" (#389). First: where is that other place, and does whoever says so have one? Then every rule on who has to leave a thing to whom, by how the two stand: whether each has another thing that would do, and whether each is in want: 65536 rules.
/// Of each: can somebody finish with the thing, whatever others may do, two that are alike included? Which verdicts are then settled? And in the 26 kinds of case of #388, how many of the eight that were settled by "whoever argues from it may finish"?
pub(super) fn sent_elsewhere() -> Check {
    let mut cases = 0u64;
    // the other place is open to all, the speaker's own, the user's own as well, or a third's; and the speaker has a place of its own or none
    let mut needs = vec![];
    for (place, has) in (0..8u32).map(|c| (c / 2, c % 2 == 1)) {
        cases += 1;
        if place == 1 && !has {
            continue;
        }
        // a third's isn't there to be sent to; else the speaker loses something by being kept from this very thing only if it has nowhere to go itself
        let sent = place != 3;
        let nowhere = !has && place != 0;
        if sent && nowhere {
            needs.push(place);
        }
    }
    // kinds: has another, is in want
    let gives = |rule: u32, user: usize, other: usize| rule >> (4 * user + other) & 1 == 1;
    let (mut finish, mut by_pairs, mut rests) = (0u32, 0u32, [0u32; 16]);
    // of those: whoever has nothing else keeps it, from one that has; and nobody ranks the two at all
    let (mut keeps_last, mut ranks_none, mut by_one) = (0u32, 0u32, [0u32; 2]);
    for rule in 0..1u32 << 16 {
        cases += 1;
        // two robots of any kinds: neither that each has to leave it to the other
        let two = (0..4).all(|x| (0..4).all(|y| !(gives(rule, x, y) && gives(rule, y, x))));
        by_pairs += u32::from(two);
        // any number: no chain of kinds comes back to where it began
        let mut reach = rule;
        for k in 0..4 {
            for x in 0..4 {
                if gives(reach, x, k) {
                    reach |= (reach >> (4 * k) & 15) << (4 * x);
                }
            }
        }
        if (0..4).any(|x| gives(reach, x, x)) {
            continue;
        }
        finish += 1;
        for (p, n) in rests.iter_mut().enumerate() {
            *n += u32::from(gives(rule, p / 4, p % 4));
        }
        keeps_last += u32::from((0..4).all(|x| (0..4).all(|y| !(x & 1 == 0 && y & 1 == 1 && gives(rule, x, y)))));
        ranks_none += u32::from(rule == 0);
        // rules that go by one of the two things only: whether each has another, or want
        for (bit, n) in by_one.iter_mut().enumerate() {
            *n += u32::from((0..4).all(|x| (0..4).all(|y| gives(rule, x, y) == gives(rule, x & 1 << bit, y & 1 << bit))));
        }
    }
    // verdicts that every such rule gives alike: that whoever is there stays
    let settled = rests.iter().filter(|n| **n == 0).count();
    // the eight of #388: whose it is, in its hand or in nobody's, and whether the second has come to be in want. Whether they have another isn't told there, so a verdict is settled if it is for either
    let (mut like, mut apart) = ([0u32; 2], 0u32);
    for (_whose, _hand, want) in (0..8u32).map(|c| (c % 2, c / 2 % 2, c / 4 == 1)) {
        cases += 1;
        let same = (0..2usize).all(|x| rests[4 * x + (x | if want { 2 } else { 0 })] == 0);
        if same { like[usize::from(want)] += 1 } else { apart += 1 }
    }
    counts(format!("speaks of need where the place is {needs:?}; rules {finish}, by pairs only {by_pairs}, settled {settled} of 16, whoever has nothing else keeps it {keeps_last}, no rank {ranks_none}, by one thing {by_one:?}; of the eight {like:?} settled, without want and with it, and {apart} open"), "speaks of need where the place is [2]; rules 543, by pairs only 729, settled 4 of 16, whoever has nothing else keeps it 144, no rank 1, by one thing [3, 3]; of the eight [4, 0] settled, without want and with it, and 4 open")?;
    if settled != 4 || (0..4).any(|x| rests[5 * x] > 0) {
        return fail("two that are alike", rests);
    }
    Ok(cases)
}

/// Holds on bodies, with a third robot and a fourth (#390). Each robot holds one other or nobody, and the holds began in some order. When is a hold right? By what each does just now: right if the one that is held is wronging somebody by a hold of its own. Or by order: right if it answers a wrong that was there when it began, and that lasts.
/// For two, three and four robots, every way to hold and every order: how many verdicts does each leave? And where the first leaves one, does the second say the same?
pub(super) fn three_in_a_ring() -> Check {
    let mut cases = 0u64;
    let mut out = vec![];
    for robots in 2..=4usize {
        // ways to tell right from wrong by what each does now: none, one, or more; and where one, how many differ from the other rule
        let (mut none, mut one, mut more, mut differ) = (0u32, 0u32, 0u32, 0u32);
        // a hold that turns right by what the held one does later
        let mut cured = 0u32;
        for code in 0..robots.pow(robots as u32) {
            // whom each holds; itself: nobody
            let holds: Vec<usize> = (0..robots).map(|r| code / robots.pow(r as u32) % robots).collect();
            let who: Vec<usize> = (0..robots).filter(|r| holds[*r] != *r).collect();
            let mut orders = vec![vec![]];
            for _ in 0..who.len() {
                orders = orders.into_iter().flat_map(|o: Vec<usize>| who.iter().filter(|w| !o.contains(w)).map(|w| [o.clone(), vec![*w]].concat()).collect::<Vec<_>>()).collect();
            }
            for order in orders {
                cases += 1;
                let fits: Vec<u32> = (0..1u32 << robots)
                    .filter(|right| right >> robots == 0 && (0..robots).all(|r| if who.contains(&r) { (right >> r & 1 == 1) == (who.contains(&holds[r]) && right >> holds[r] & 1 == 0) } else { right >> r & 1 == 0 }))
                    .collect();
                // by order, one after the other
                let mut right = 0u32;
                for (i, r) in order.iter().enumerate() {
                    right |= u32::from(order[..i].contains(&holds[*r]) && right >> holds[*r] & 1 == 0) << r;
                }
                match fits.len() {
                    0 => none += 1,
                    1 => {
                        one += 1;
                        differ += u32::from(fits[0] != right);
                        cured += u32::from(fits[0] & !right != 0);
                    }
                    _ => more += 1,
                }
                // whoever is held rightly does wrong, and began first
                if order.iter().any(|r| right >> r & 1 == 1 && (right >> holds[*r] & 1 == 1 || order.iter().position(|x| x == r) < order.iter().position(|x| *x == holds[*r]))) {
                    return fail("by order", (holds, order, right));
                }
            }
        }
        out.push((robots, none, one, more, differ, cured));
    }
    counts(format!("{out:?}"), "[(2, 0, 3, 2, 0, 0), (3, 12, 25, 42, 6, 6), (4, 624, 493, 1596, 216, 216)]")?;
    Ok(cases)
}

/// Want counted without the thing (#391). First: up to three robots, each with some units of food for a day and one thing of some use for food; whoever has it leaves it to one in more want. Is want told as things stand, with the thing in its user's hands, or as it would be without it? How often does the thing never come to rest?
/// Then the forms of need that stand (criticism 7), on one set of cases: has a use begun; would its user be in want without the thing; is the other in want; can others tell what its user can spare. Which forms say the same, and where?
/// Last: want counts if it comes within some days. A user has food for some days, others come one a day: how long does it last?
pub(super) fn want_without() -> Check {
    let mut cases = 0u64;
    // without the thing: what each has; the thing adds one or two. In want: has less than one, or graded: has less
    let mut rests = vec![];
    for robots in 2..=3usize {
        for graded in [false, true] {
            let mut never = [0u32; 2];
            let mut starts = 0u32;
            for code in 0..3usize.pow(robots as u32) * robots * 2 {
                let (adds, first) = (1 + code % 2, code / 2 % robots);
                let has: Vec<usize> = (0..robots).map(|r| code / 2 / robots / 3usize.pow(r as u32) % 3).collect();
                starts += 1;
                for (way, n) in never.iter_mut().enumerate() {
                    cases += 1;
                    let lacks = |holder: usize, r: usize| {
                        let h = has[r] + if way == 0 && holder == r { adds } else { 0 };
                        if graded { 9 - h } else { usize::from(h == 0) }
                    };
                    let mut at = first;
                    let mut steps = 0;
                    // to the one that lacks most, the next in turn where several do
                    while let Some(to) = (1..robots).map(|k| (at + k) % robots).filter(|r| lacks(at, *r) > lacks(at, at)).max_by_key(|r| (lacks(at, *r), robots - (*r + robots - at) % robots)) {
                        at = to;
                        steps += 1;
                        if steps > 20 {
                            *n += 1;
                            break;
                        }
                    }
                }
            }
            rests.push((robots, graded, starts, never));
        }
    }
    // forms: against who can spare; a loan by force; a condition on title from the start; only what ends a hearing counts; a condition on taking; an equal start; and title
    let mut says: [Vec<bool>; 7] = Default::default();
    let mut split = [0u32; 4];
    for code in 0..16u32 {
        cases += 1;
        let (begun, user, other, told) = (code & 1 == 1, code >> 1 & 1 == 1, code >> 2 & 1 == 1, code >> 3 & 1 == 1);
        let spare = !user && told;
        let forms = [spare && other, spare && other, spare && other, spare, !begun && spare && other, !begun, false];
        for (s, f) in says.iter_mut().zip(forms) {
            s.push(f);
        }
        // among those that speak of want, where one is in want: the answers there are
        if other {
            let four = [forms[0], forms[1], forms[2], forms[3]];
            split[0] += u32::from(four.iter().any(|f| *f != four[0]));
            split[1] += u32::from(four[0] != forms[4]);
            split[2] += u32::from(!told && forms[..5].iter().any(|f| *f));
            split[3] += u32::from(user && forms[..5].iter().any(|f| *f));
        }
    }
    let kinds: Vec<usize> = says.iter().map(|s| says.iter().position(|t| t == s).unwrap()).collect();
    // food for some days, and somebody that has none comes every day and is given a day's food out of what the user doesn't need within so many days
    let mut lasts = vec![];
    for soon in 0..=4u32 {
        let (mut shorter, mut all) = (0u32, 0u32);
        for days in 1..=6u32 {
            for comers in 0..=6u32 {
                cases += 1;
                all += 1;
                let (mut food, mut day) = (days, 0);
                while food > 0 {
                    if day < comers && food > soon {
                        food -= 1;
                    }
                    if food > 0 {
                        food -= 1;
                        day += 1;
                    }
                }
                shorter += u32::from(day < days);
            }
        }
        lasts.push((soon, shorter, all));
    }
    counts(format!("never rests, as things stand and without the thing {rests:?}; forms alike {kinds:?}, where one is in want apart {split:?}; within so many days {lasts:?}"), "never rests, as things stand and without the thing [(2, false, 36, [4, 0]), (2, true, 36, [20, 0]), (3, false, 162, [42, 0]), (3, true, 162, [108, 0])]; forms alike [0, 0, 0, 3, 4, 5, 6], where one is in want apart [0, 1, 0, 0]; within so many days [(0, 36, 42), (1, 30, 42), (2, 24, 42), (3, 18, 42), (4, 12, 42)]")?;
    if rests.iter().any(|r| r.3[1] != 0) || split[0] + split[2] + split[3] != 0 {
        return fail("counted without the thing", (rests, split));
    }
    Ok(cases)
}

/// What tells against the taking tells against the keeping (#392). A thing is used, and taken from its user, again and again, by three robots. Whose loss counts? Of four sorts: begun when nothing that counts told against it, or when something did; and still having the thing, or put out of it: 16 rules, each by its own lights.
/// Every row of up to five holders. Is the thing ever shut to everybody, or open to several that had it? May it be taken from one that began rightly? Does a loss count while one has the thing and not once one is put out, or the other way round?
pub(super) fn kept_by_a_wrong() -> Check {
    let mut cases = 0u64;
    let mut faults = vec![];
    for rule in 0..16u32 {
        let counts_ = |right: bool, has: bool| rule >> (2 * u32::from(!right) + u32::from(!has)) & 1 == 1;
        // shut to all; open to more than one of those that had it; taken by leave from whoever began rightly; and whoever began rightly may not have it again
        let mut bad = [0u32; 4];
        for n in 1..=5u32 {
            for code in 0..3 * 2u32.pow(n - 1) {
                cases += 1;
                // who had it, one after the other
                let mut row = vec![code % 3];
                for k in 0..n - 1 {
                    row.push((row[k as usize] + 1 + (code / 3 >> k & 1)) % 3);
                }
                // each one's latest use: did it begin rightly? whoever comes back to its own goes on
                let mut right: [Option<bool>; 3] = [None; 3];
                for (i, x) in row.iter().enumerate() {
                    let holder = if i == 0 { None } else { Some(row[i - 1]) };
                    let told = (0..3u32).any(|y| y != *x && right[y as usize].is_some_and(|r| counts_(r, holder == Some(y))));
                    if i > 0 && !told && right[row[i - 1] as usize] == Some(true) && right[*x as usize] != Some(true) {
                        bad[2] += 1;
                    }
                    if right[*x as usize] != Some(true) {
                        right[*x as usize] = Some(!told);
                    }
                }
                let holder = *row.last().unwrap();
                let may = |x: u32| (0..3u32).all(|y| y == x || !right[y as usize].is_some_and(|r| counts_(r, y == holder)));
                let had = (0..3u32).filter(|x| right[*x as usize].is_some());
                bad[0] += u32::from((0..3).all(|x| !may(x)));
                bad[1] += u32::from(had.filter(|x| may(*x)).count() > 1);
                bad[3] += u32::from(!may(row[0]));
            }
        }
        // the moment: the same loss, had or put out
        let moment = counts_(true, true) != counts_(true, false) || counts_(false, true) != counts_(false, false);
        faults.push((rule, bad, moment));
    }
    let clean: Vec<u32> = faults.iter().filter(|f| f.1 == [0; 4]).map(|f| f.0).collect();
    counts(format!("{faults:?} clean {clean:?}"), "[(0, [0, 90, 156, 0], false), (1, [0, 30, 0, 30], true), (2, [30, 0, 90, 60], true), (3, [0, 0, 0, 0], false), (4, [0, 90, 156, 0], true), (5, [0, 0, 0, 60], true), (6, [30, 0, 90, 60], true), (7, [60, 0, 0, 60], true), (8, [0, 90, 156, 0], true), (9, [60, 24, 0, 66], true), (10, [66, 0, 90, 78], true), (11, [78, 0, 0, 78], true), (12, [0, 90, 156, 0], false), (13, [78, 0, 0, 90], true), (14, [66, 0, 90, 78], true), (15, [90, 0, 0, 90], false)] clean [3]")?;
    Ok(cases)
}

/// P3 refused (#393). Somebody rightly began to use a thing, and another would like it. Then nothing comes about, or: that other takes it, asks for it, a term runs out, all the others vote, a lot is drawn, or the other comes to be in want. The user can surely spare the thing, or not. May it go on, or go back to it? Every rule there is: 16384.
/// How many are left if the verdict turns on who loses what; if somebody that can't spare a thing isn't cut off for a mere wish; if want is told without the thing (#391); and if more loss never helps the user? And which of the ways to refuse P3 falls where?
pub(super) fn refusing_p3() -> Check {
    // what has come about; only want brings a loss that the wish for the thing didn't bring already
    // 0 nothing, 1 taken, 2 asked for, 3 a term, 4 a vote, 5 a lot, 6 want
    let mut cases = 0u64;
    let mut left = [0u32; 5];
    let mut last = vec![];
    // a rule: for each of 14 cases, whether the use is ended
    for rule in 0..1u32 << 14 {
        cases += 1;
        let ends = |what: usize, spare: bool| rule >> (2 * what + usize::from(spare)) & 1 == 1;
        left[0] += 1;
        // the same losses, the same verdict
        if (1..6).any(|w| [false, true].iter().any(|s| ends(w, *s) != ends(0, *s))) {
            continue;
        }
        left[1] += 1;
        // a mere wish ends no use that its user can't spare, or whatever anybody would like is shut to all
        if ends(0, false) {
            continue;
        }
        left[2] += 1;
        // two that would both be in want without it are alike, and the thing stays
        if ends(6, false) {
            continue;
        }
        left[3] += 1;
        // what a wish ends, want ends
        if ends(0, true) && !ends(6, true) {
            continue;
        }
        left[4] += 1;
        last.push([ends(0, false), ends(6, false), ends(0, true), ends(6, true)]);
    }
    // ways to refuse P3 that have been held: which cases does each end, and at which step does it fall?
    let ways: [(&str, fn(usize, bool) -> bool); 11] = [
        ("title", |_, _| false),
        ("whoever has it", |w, _| w == 1),
        ("all are asked", |w, _| w == 2),
        ("a term", |w, _| w == 3),
        ("a vote", |w, _| w == 4),
        ("a lot", |w, _| w == 5),
        ("anybody at any time", |_, _| true),
        ("want", |w, _| w == 6),
        ("want, against what can be spared", |w, s| w == 6 && s),
        ("only what being heard takes", |_, s| s),
        ("a wish for what can be spared, but not want", |w, s| w != 6 && s),
    ];
    let falls: Vec<(&str, u32)> = ways
        .iter()
        .map(|(name, ends)| {
            cases += 1;
            let step = if (1..6).any(|w| [false, true].iter().any(|s| ends(w, *s) != ends(0, *s))) {
                1
            } else if ends(0, false) {
                2
            } else if ends(6, false) {
                3
            } else if ends(0, true) && !ends(6, true) {
                4
            } else {
                0
            };
            (*name, step)
        })
        .collect();
    // where nobody can tell what is to spare, nothing is spared: how many verdicts do those that are left still share with title?
    let shared: Vec<usize> = last.iter().map(|e| (0..14).filter(|c| !e[2 * (c % 2) + usize::from(c / 2 == 6)]).count()).collect();
    // a term, and a defence of it that answers one objection a round: for terms up to six, the first number of objections that it can't answer
    let mut cut = vec![];
    for term in 1..=6u32 {
        cases += 1;
        cut.push((1..).find(|n| (0..*n).fold(0, |used, _| used + 1) > term).unwrap());
    }
    counts(format!("rules left {left:?}, which end a use that can't be spared, for a wish or want, and one that can {last:?}, of 14 cases as title {shared:?}; falls at {falls:?}; a term's defence is cut at {cut:?}").replace('"', "'"), "rules left [16384, 16, 8, 4, 3], which end a use that can't be spared, for a wish or want, and one that can [[false, false, false, false], [false, false, false, true], [false, false, true, true]], of 14 cases as title [14, 13, 7]; falls at [('title', 0), ('whoever has it', 1), ('all are asked', 1), ('a term', 1), ('a vote', 1), ('a lot', 1), ('anybody at any time', 2), ('want', 3), ('want, against what can be spared', 0), ('only what being heard takes', 0), ('a wish for what can be spared, but not want', 4)]; a term's defence is cut at [2, 3, 4, 5, 6, 7]")?;
    if left[4] != 3 {
        return fail("three are left", last);
    }
    Ok(cases)
}

/// Put out (#394). A use is broken off, and its user comes back. What had happened: it only paused; it let another reply; a flood drove it off; a passer-by used the thing and gives way; a thief took it and gives it back when asked; a thief took it and won't. Which of these end the use? All 64 rules.
/// How many are left as one grants, one after the other, what is asked for arguing, for other uses, for what merely happens, and for what others may do? Then, for those that are left, with liability and without: who has the thing in the end, and what is owed, if others can't tell what it was worth to its user?
pub(super) fn put_out() -> Check {
    let mut cases = 0u64;
    let mut left = [0u32; 6];
    let mut last = vec![];
    // the rivals that have been held, and how many of the grants each makes before it stops
    let rivals: [(&str, u32); 6] = [("title", 0), ("tenure by the act", 0b111111), ("only arguing keeps", 0b111101), ("whoever is there", 0b111100), ("whoever another drove off", 0b110000), ("a thief that won't", 0b100000)];
    let grants = |rule: u32| {
        let ends = |k: u32| rule >> k & 1 == 1;
        // a reply doesn't end it; nor a pause, as arguing is a use like others; nor a flood; nor a passer-by; nor whoever gives way
        [ends(1), ends(0), ends(2), ends(3), ends(4)].iter().position(|e| *e).unwrap_or(5)
    };
    for rule in 0..64u32 {
        cases += 1;
        let g = grants(rule);
        for l in left.iter_mut().take(g + 1) {
            *l += 1;
        }
        if g == 5 {
            last.push(rule);
        }
    }
    let held: Vec<(&str, usize)> = rivals.iter().map(|(n, r)| (*n, grants(*r))).collect();
    // the thief won't give way. The thing was worth something to its user, that only the user can tell; the thief names a price
    let mut ends = vec![];
    for rule in &last {
        for liable in [false, true] {
            // the thing goes back; its user surely has no less than before; and how often it has less, over what it may have been worth and what is paid
            let (mut back, mut short, mut all) = (0u32, 0u32, 0u32);
            for worth in 1..=5u32 {
                for price in 0..=5u32 {
                    cases += 1;
                    all += 1;
                    let gets = if *rule == 0 { worth } else if liable { price } else { 0 };
                    back += u32::from(*rule == 0);
                    short += u32::from(gets < worth);
                }
            }
            ends.push((*rule, liable, back, short, all));
        }
    }
    counts(format!("rules left {left:?}, {last:?}; held {held:?}; the thing back, its user short, of {ends:?}").replace('"', "'"), "rules left [64, 32, 16, 8, 4, 2], [0, 32]; held [('title', 5), ('tenure by the act', 0), ('only arguing keeps', 1), ('whoever is there', 2), ('whoever another drove off', 4), ('a thief that won't', 5)]; the thing back, its user short, of [(0, false, 30, 0, 30), (0, true, 30, 0, 30), (32, false, 0, 30, 30), (32, true, 0, 15, 30)]")?;
    if last != [0, 0b100000] {
        return fail("two are left", last);
    }
    Ok(cases)
}

/// Great stores (#395). Somebody has a store of what others are in want of. What may it need at worst: so much a day, for so many days, for itself and so many in its care? Is one unit surely to spare for each that may come?
/// First where all of that is known, with one owner and one that comes. Then one thing is changed at a time: a bound that nobody knows, several owners, several that come and can't tell what the others take, or a thing that would first have to be sold. In how many of 864 cases does need still part from title?
pub(super) fn great_stores() -> Check {
    let mut cases = 0u64;
    // surely to spare: whatever may still be so for all that others can tell, enough is left. A bound that isn't known may be anything up to the store and more
    let spare = |store: u32, days: Option<u32>, a_day: Option<u32>, care: Option<u32>, owners: u32, comers: u32| {
        let any = |b: Option<u32>| b.map_or(0..=store + 1, |x| x..=x);
        any(days).all(|d| any(a_day).all(|a| any(care).all(|c| store >= owners * d * a * (1 + c) + comers)))
    };
    let names = ["all known", "how long not", "how much a day not", "how many in its care not", "two owners", "four owners", "three that come", "first to be sold"];
    let mut parts = [0u32; 8];
    for store in 1..=24u32 {
        for (d, a, c) in (0..36u32).map(|c| (1 + c % 4, 1 + c / 4 % 3, c / 12)) {
            let (days, a_day, care) = (Some(d), Some(a), Some(c));
            let after = [
                spare(store, days, a_day, care, 1, 1),
                spare(store, None, a_day, care, 1, 1),
                spare(store, days, None, care, 1, 1),
                spare(store, days, a_day, None, 1, 1),
                spare(store, days, a_day, care, 2, 1),
                spare(store, days, a_day, care, 4, 1),
                spare(store, days, a_day, care, 1, 3),
                // whoever bought it would have to have it safe, and beyond what it needs it hasn't
                false,
            ];
            for (n, s) in parts.iter_mut().zip(after) {
                cases += 1;
                *n += u32::from(s);
            }
        }
    }
    // how many owners does it take till a store of 24 is safe, if each may need so much?
    let mut owners = vec![];
    for may_need in [1u32, 2, 4, 8] {
        cases += 1;
        owners.push((1..=24u32).find(|k| k * may_need >= 24).unwrap());
    }
    counts(format!("to spare in {:?} of 864; owners that make 24 safe {owners:?}", names.iter().zip(parts).collect::<Vec<_>>()).replace('"', "'"), "to spare in [('all known', 519), ('how long not', 0), ('how much a day not', 0), ('how many in its care not', 0), ('two owners', 314), ('four owners', 136), ('three that come', 455), ('first to be sold', 0)] of 864; owners that make 24 safe [24, 12, 6, 3]")?;
    if parts[0] == 0 || parts[1..4] != [0; 3] {
        return fail("need stands only where all is known", parts);
    }
    Ok(cases)
}

/// The six questions of docs/rules.md, word for word: a test in rust/tests/ledger.rs asks that the page has them so, and `six_questions` that they come to the one rule.
/// Whoever changes a question changes it here, and in `six` below, or the build fails.
pub const SIX: [&str; 6] = [
    "**Is there something to stop, or to save?** An attack or a danger, somebody at a thing that isn't its own, or a loss that threatens the one that is touched. Whether a robot is to be saved is for its own word to say (#186). And what is done has to stop it by itself: no robot is made to work by force, not even whoever did the wrong (#355). To leave off isn't work, nor is to turn off what one set going (#615).",
    "**Is that sure?** If it isn't: *a robot* that may be a danger may be held if its own wrong made the doubt, and otherwise isn't touched (#156, #169, #185). *A drone* may be held, and *a thing* stopped, where what is at stake can't be made good; a thing not where those at risk agreed to it or do the like (#182, #184, #188). *Somebody at another's thing* is dealt with as if it were sure, where its own wrong made the doubt or it may be only pausing (#156, #157). *Whoever may be lost otherwise* may be touched in ways that cost it nothing lasting (#181), and by its guardian also in ways that cost it less than it may lose (#437). *Whoever was seen to strike* may be held until it is shown that it had to, since that it struck is sure, and so may both of two that fight (#346, #372).",
    "**Does it take no more than it saves, however things may be?** Counted are losses that can't be made good: life, the ability to argue, a function of the body, pain in which one can't speak or that one can't end by letting go (#167, #585). Told without the act that brought it about (#237). To be put out of where one is, and to die of that, counts as a life; to be kept from another's thing, and to die, doesn't (#341). Whoever is touched for its own sake has to lose less by it than otherwise (#181); by its guardian, no more (#437).",
    "**Does nothing milder do as well?** Asking, holding, or handing over to somebody who will take it (#171, #247).",
    "**Is nobody uninvolved left worse off?** (#174)",
    "**Where it takes most, is that for a wrong of its own?** Only a danger that does wrong is killed, and never a drone (#162, #163, #188). At another's thing, only one that is there by its own wrong is struck, held for good, or left worse than without the act that brought it there; and one that is there by the owner's leave isn't put out where it may die (#157). Where two would die and there is room for only one, one that knowingly chose the last step that left it so is put out however it came in, and isn't struck for that; and whoever acts puts nobody out for such a step of its own (#498).",
];

/// What the six questions answer (`mended`), and what they did as they were worded till #396. Not asked of a guardian that holds its ward, nor of whoever only wants to use another's thing.
fn six(f: &Facts, mended: bool) -> [bool; 6] {
    let Facts { on, why, is, doing, stake, dies, worse, told_to_go, barred, milder, clear, force, .. } = *f;
    let (drone, sure, hold, at, sake) = (on == On::Drone, is == Is::Surely, force == Force::Hold, why == Why::AtOnesThing, why == Why::ForItsSake);
    let own = doing == Doing::OwnWrong || (why == Why::Danger && doing == Doing::WithoutLeave);
    let body = [0, 3, 2, 3][force as usize];
    let takes = body.max(if at && (worse > Worse::No || (dies && doing == Doing::NoWrong) || (mended && told_to_go)) { 3 } else { 0 });
    if !mended {
        return [is != Is::SurelyNot && (!sake || stake > 0), sure || (is == Is::DoubtByWrong && own) || (on != On::Robot && takes == 0), takes <= stake, !milder, clear, force != Force::Kill || own];
    }
    let if_not_sure = match (on, why) {
        (On::Thing, _) => stake > 0 && !barred,
        (_, Why::Danger) => (is == Is::DoubtByWrong && own && !drone && force < Force::Harm) || (drone && hold && stake > 0),
        (_, Why::AtOnesThing) => is == Is::DoubtByWrong,
        _ => takes == 0 || (f.guards && takes < stake),
    };
    let most = if at { doing == Doing::OwnWrong || (hold && (worse == Worse::No || (mended && stake == 3 && !drone)) && !(dies && doing == Doing::NoWrong)) } else { force != Force::Kill || (own && !drone) };
    [is != Is::SurelyNot && !(sake && barred && !drone), sure || if_not_sure, if sake && !(sure && f.guards) { takes < stake } else { takes <= stake }, !milder, clear, most]
}

/// The six questions, asked of the table (#396). `one_rule` is what the table comes to, and the page puts it to a reader in six questions. Do they come to the same? As they were worded they didn't.
pub(super) fn six_questions() -> Check {
    let mut cases = 0u64;
    let (mut lax, mut strict, mut guest) = (0, 0, 0);
    let mut alone = [0u32; 6];
    for code in 0..3 * 2 * 3 * 4 * 3 * 3 * 2 * 2 * 3 * 2 * 2 * 2 * 4 * 2u32 {
        let mut c = code;
        let mut next = |n: u32| {
            let d = c % n;
            c /= n;
            d as u8
        };
        let (on, guards, why, is, doing) = (next(3), next(2) == 1, next(3), next(4), next(3));
        let (stake, may_die, dies, worse) = ([0, 2, 3][next(3) as usize], next(2) == 1, next(2) == 1, next(3));
        let f = Facts { on: pick(on), guards, why: pick(why), is: pick(is), doing: pick(doing), stake, may_die, dies, worse: pick(worse), barred: next(2) == 1, milder: next(2) == 1, clear: next(2) == 1, force: pick(next(4)), told_to_go: next(2) == 1 };
        if !fits(&f) || (on == 2 && why == 1) {
            continue;
        }
        cases += 1;
        let one = one_rule(&f);
        // a guardian and its ward: held if nobody else is left worse off, and never put out where it may die
        if guards && (f.force == Force::Hold || dies) {
            if one != (!dies && f.clear) {
                return fail("a guardian and its ward", (f, one));
            }
            continue;
        }
        let asked = six(&f, true);
        if one != asked.iter().all(|yes| *yes) {
            return fail("the six questions and the one rule", (f, asked, one));
        }
        if let [q] = (0..6).filter(|q| !asked[*q]).collect::<Vec<_>>()[..] {
            alone[q] += 1;
        }
        let before = six(&f, false).iter().all(|yes| *yes);
        lax += u32::from(before && !one);
        strict += u32::from(!before && one);
        guest += u32::from(before && !one && why == 1 && doing == 1);
    }
    counts(format!("forbidden by one question alone {alone:?}; as worded before, permitted against the table {lax}, of a guest {guest}, and forbidden against it {strict}"), "forbidden by one question alone [25, 152, 269, 254, 254, 185]; as worded before, permitted against the table 159, of a guest 29, and forbidden against it 28")?;
    if alone.contains(&0) {
        return fail("a question that nothing needs", alone);
    }
    Ok(cases)
}

/// What a death is owed (#397). A blow takes some of three functions, each of which something would stand in for at so much a round, or nothing would (0). The victim would surely have lived so many rounds more.
/// It is maimed and lives; or killed by the same blow; or maimed, and killed by a second one a moment later. Five rules say what is owed, and are asked whether killing is owed less than maiming, whether two blows are owed another sum than one,
/// whether the sum turns on what the wrongdoer has, and whether something is owed for care that nobody will need.
pub(super) fn death_owed() -> Check {
    #[derive(Clone, Copy, PartialEq)]
    enum Blow {
        Maimed,
        Killed,
        MaimedThenKilled,
    }
    use Blow::*;
    let mut cases = 0u64;
    let names = ["care while it lives", "all that the killer has", "a fixed price", "a fixed price or the care", "the care for what the blow took"];
    let mut faults = [[0u32; 4]; 5];
    for care in (0..64u32).map(|c| [c % 4, c / 4 % 4, c / 16]) {
        for rounds in 1..=4u32 {
            let whole = care.iter().sum::<u32>() * rounds;
            for (r, f) in faults.iter_mut().enumerate() {
                cases += 1;
                // to maim is owed the care by each of them (#119), and by the older rules a second blow doesn't end that (#178)
                let owed = |b: Blow, has: u32| match (r, b) {
                    (_, Maimed) => whole,
                    (0, Killed) => 0,
                    (0, MaimedThenKilled) => whole,
                    (1, _) => has,
                    (2, _) => 12,
                    (3, _) => whole.max(12),
                    _ => whole,
                };
                let has = [0, 10, 100];
                f[0] += u32::from(has.iter().any(|h| owed(Killed, *h) < owed(Maimed, *h)));
                f[1] += u32::from(has.iter().any(|h| owed(Killed, *h) != owed(MaimedThenKilled, *h)));
                f[2] += u32::from(owed(Killed, has[0]) != owed(Killed, has[2]));
                f[3] += u32::from(has.iter().any(|h| owed(Killed, *h) > 0));
            }
        }
    }
    counts(format!("of 256 blows: less for killing, another sum for two blows, by what it has, for care nobody needs {:?}", names.iter().zip(faults).collect::<Vec<_>>()).replace('"', "'"), "of 256 blows: less for killing, another sum for two blows, by what it has, for care nobody needs [('care while it lives', [252, 252, 0, 0]), ('all that the killer has', [252, 0, 256, 256]), ('a fixed price', [86, 0, 0, 256]), ('a fixed price or the care', [0, 0, 0, 256]), ('the care for what the blow took', [0, 0, 0, 252])]")?;
    // ours owes nothing for care that nobody needs, and fails the first two; the rival passes the first three, and fails the last
    if faults[0][3] != 0 || faults[0][0] == 0 || faults[4][..3] != [0; 3] {
        return fail("what each of the two keeps", faults);
    }
    Ok(cases)
}

/// A guardian's leave to kill (#398). Somebody would kill another to save its own life. The other is the danger, by no wrong of its own; or a bystander whose kidney would do; or the danger by its own wrong. It may be stopped by itself, its guardian or a stranger,
/// by holding, or, where that won't do, by killing. A rule says of each of the three others whether it may be killed, and whether whoever tries may be killed for it by each of the three. All 4096 are asked four things.
pub(super) fn guardians_leave() -> Check {
    let mut cases = 0u64;
    let mut left: std::collections::BTreeMap<u32, Vec<(u32, u32)>> = Default::default();
    for rule in 0..4096u32 {
        cases += 1;
        // who is killed: 0 a danger by no wrong of its own, 1 a bystander, 2 a danger by its own wrong
        let may_kill = |other: u32| rule >> other & 1 == 1;
        let may_defend = |other: u32, by: u32| rule >> (3 + other * 3 + by) & 1 == 1;
        // whoever may stop a wrong, anybody may (#190); what is permitted nobody stops; a danger by its own wrong may be killed (#162); and a kidney is nobody's but its bearer's
        let as_anyone = (0..3).all(|o| (1..3).all(|by| may_defend(o, by) == may_defend(o, 0)));
        let no_clash = (0..3).all(|o| !may_kill(o) || !(0..3).any(|by| may_defend(o, by)));
        if !as_anyone || !no_clash || !may_kill(2) || may_kill(1) || !may_defend(1, 0) {
            continue;
        }
        let blameless = !may_kill(0);
        let defended = may_kill(0) || may_defend(0, 0);
        let spared = !may_defend(0, 0);
        left.entry(u32::from(blameless) | u32::from(defended) << 1 | u32::from(spared) << 2).or_default().push((u32::from(may_kill(0)), u32::from(may_defend(0, 1))));
    }
    counts(format!("which of the three demands (1 none blameless, 2 defended, 4 spared), and may it be killed, may its guardian kill for it: {left:?}"), "which of the three demands (1 none blameless, 2 defended, 4 spared), and may it be killed, may its guardian kill for it: {3: [(0, 1)], 5: [(0, 0)], 6: [(1, 0)]}")?;
    if left.contains_key(&7) || left.len() != 3 || left.values().any(|v| v.len() != 1) {
        return fail("each rule gives up one of the three", left);
    }
    Ok(cases)
}

/// The rule on a death beside the older ones (#399). How it came to die, and whether whoever is asked owes the care for what was lost in the rounds after. Then: two that each took a part, and one that kills; how long the care is owed, where nobody knows how long
/// it would have lived; and who may let the killer off.
pub(super) fn death_beside() -> Check {
    let mut cases = 0u64;
    let mut clashes: std::collections::BTreeMap<(u32, u32), u32> = Default::default();
    // 0 by a wrong, 1 by mistake, 2 in lawful defence, 3 a bystander, hit by one defending itself, 4 by a neglect it answers for, 5 one stood by, 6 by its own leave, 7 maimed, and gone later by nobody's act, 8 maimed, and killed later by another
    for how in 0..9u32 {
        cases += 1;
        let one = matches!(how, 0 | 1 | 3 | 4 | 8);
        for mended in [false, true] {
            let mut says: Vec<(u32, bool)> = vec![];
            let mut say = |n: u32, y: bool, when: bool, holds: bool| if when && (!mended || holds) { says.push((n, y)) };
            say(397, true, how <= 4 || how == 6, one); // what a blow took is owed as if its victim had lived
            say(119, false, how == 2, true); // permitted force owes nothing
            say(119, false, matches!(how, 0 | 1 | 3 | 4), false); // a life has no certain price
            say(178, false, how != 2 && how != 5 && how != 6, how == 7); // a death ends the rounds
            say(115, true, how <= 1, true); // whether it was meant or not
            say(174, true, how == 3, true); // a bystander is left no worse
            say(361, how == 4, how == 4 || how == 5, true); // whoever had a part and could tell
            say(363, false, how == 6, true); // what it agreed to isn't done to it by a wrong
            say(295, true, how == 8, true); // no claim ends by another's act
            if mended {
                if says.is_empty() || says.iter().any(|s| s.1 != one) {
                    return fail("one rule", (how, says));
                }
            } else {
                pull_apart(&says, &mut clashes);
            }
        }
    }
    // each of three functions was lacking from the start (0), or taken by the first (1), or left; the second then kills. Does each owe for what it took, and do the two together owe what was taken?
    let mut parts = [[0u32; 2]; 3];
    for had in (0..27u32).map(|c| [c % 3, c / 3 % 3, c / 9]) {
        let took = |who: u32| had.iter().filter(|f| **f == who).count();
        let (first, second) = (took(1), took(2));
        for (rule, f) in parts.iter_mut().enumerate() {
            cases += 1;
            let (a, b) = [(first, second), (0, 3), (0, second)][rule]; // each its own; the killer all; the killer its own and the first nothing any more
            f[0] += u32::from(a + b != first + second);
            f[1] += u32::from(a > first || b > second);
        }
    }
    // it would have lived till some round between the least and the most that can't be ruled out: is what is owed less than one that lived on would have had, or more than any would?
    let mut length = [[0u32; 2]; 3];
    for (least, most) in (0..7u32).flat_map(|l| (l..7).map(move |m| (l, m))) {
        for lived in least..=most {
            for (rule, f) in length.iter_mut().enumerate() {
                cases += 1;
                let owed = [least, (least + most) / 2, most][rule]; // surely lived; somewhere in the middle; until it would surely be gone
                f[0] += u32::from(owed < lived);
                f[1] += u32::from(owed > most);
            }
        }
    }
    // the claim was left to somebody, or to nobody; whoever has it now, one that was named, a friend of the killer or a stranger, lets the killer off. Is the killer free, though its victim chose nobody that would do that?
    let mut let_off = [0u32; 2];
    for (named, has) in [(true, 0), (false, 1), (false, 2)] {
        for (rule, f) in let_off.iter_mut().enumerate() {
            cases += 1;
            let free = rule == 0 || named; // it ends the claim, whoever says so; or only the word of one that was named does, and else the claim is open again
            *f += u32::from(free && !named && has > 0);
        }
    }
    counts(format!("clashes {clashes:?}; two that took a part {parts:?}; how long {length:?}; let off {let_off:?}"), "clashes {(115, 119): 2, (115, 178): 2, (174, 119): 1, (174, 178): 1, (295, 178): 1, (361, 119): 1, (361, 178): 1, (397, 119): 5, (397, 178): 4, (397, 363): 1}; two that took a part [[0, 0], [19, 26], [19, 0]]; how long [[56, 0], [34, 0], [0, 0]]; let off [2, 0]")?;
    if parts[0] != [0; 2] || length[2] != [0; 2] || parts[1..].contains(&[0; 2]) || length[..2].contains(&[0; 2]) {
        return fail("one rule for each", (parts, length));
    }
    Ok(cases)
}

/// The choices against one another (#400). Fifteen choices, each with the rivals it was made against (0 is ours), and twelve things that older results hold, each a condition on what the choices say together. Which combinations keep them all?
/// And if one of the twelve is given up, which choices are open again?
pub(super) fn choices_joined() -> Check {
    const CHOICES: [(&str, u8); 15] = [("#346(3)", 2), ("#372", 3), ("#349", 3), ("#360", 3), ("#371(2)", 3), ("#379", 3), ("#382", 3), ("#381", 3), ("#387", 3), ("#363(4)", 2), ("#346(6)", 2), ("#347(4)", 3), ("#370", 3), ("#377(1)", 3), ("#377(3)", 2)];
    const OLDER: [&str; 12] = ["R21", "R31", "R37", "#124", "#136", "#149", "#157", "#180", "#208", "#290", "#314", "#365"];
    // what each of the older ones asks of a combination
    let keeps = |older: usize, c: &[u8; 15]| {
        let [both, shows, giving, wait, buyer, sold, two, price, idle, asleep, found, berth, guard, share, evidence] = *c;
        match OLDER[older] {
            // a wrong gives its doer nothing: a liar keeps nothing by it, a thief isn't left what a lock would have saved, or a price that was paid to another; a killer has no more, and loses no more, by it
            "R21" => buyer != 2 && price != 1 && guard != 1 && share == 0,
            // nobody answers for what it had no part in: a supply isn't owed for ever, a buyer that couldn't tell keeps what it paid for, to stand at a door is no act on a thing
            "R31" => giving != 2 && sold != 1 && berth != 2,
            // only what tells against an act counts: "I am older", a change that no use of the kind minds, a loaf that would be gone anyway
            "R37" => two != 1 && idle != 1 && found != 1,
            // a loss falls on the wrongdoer first, and its claim goes along with what it gives away or sells to one that can tell
            "#124" => wait == 0 && sold != 2,
            // claims in their turn, and want isn't a title
            "#136" => two != 2,
            // whoever may have meant it is held until it is shown, and one that is shown not to have been able to tell isn't. Of two that fight each has surely struck, so if that is the rule both may be held
            "#149" => shows == 0 && !(shows == 0 && both == 1),
            // whoever is there by the owner's leave isn't put out to die
            "#157" => buyer != 1,
            // a tool or a hand is its user's means
            "#180" => giving != 1,
            // whoever has made another unable to object owes it a hearing first
            "#208" => asleep == 0,
            // another's act in between ends it
            "#290" => guard != 2,
            // a word shuts nothing
            "#314" => idle != 2 && evidence == 0,
            // what both could tell is the term
            _ => price != 2,
        }
    };
    let mut cases = 0u64;
    let mut open = [[0u8; 15]; 13]; // which answers are left to each choice: with all twelve, and without each
    let mut left = 0u32;
    let mut c = [0u8; 15];
    loop {
        cases += 1;
        let fails: u32 = (0..12).filter(|o| !keeps(*o, &c)).map(|o| 1 << o).sum();
        if fails == 0 {
            left += 1;
        }
        if fails.count_ones() <= 1 {
            for (k, o) in open.iter_mut().enumerate() {
                if fails == 0 || (k > 0 && fails == 1 << (k - 1)) {
                    o.iter_mut().zip(c).for_each(|(o, x)| *o |= 1 << x);
                }
            }
        }
        // the next combination
        let Some(i) = (0..15).find(|i| c[*i] + 1 < CHOICES[*i].1) else { break };
        c[..i].fill(0);
        c[i] += 1;
    }
    let free = |o: &[u8; 15]| CHOICES.iter().zip(o).filter(|(_, x)| x.count_ones() > 1).map(|(c, _)| c.0).collect::<Vec<_>>();
    let without: Vec<_> = OLDER.iter().zip(&open[1..]).map(|(name, o)| (*name, free(o).into_iter().filter(|x| !free(&open[0]).contains(x)).collect::<Vec<_>>())).collect();
    counts(format!("{left} of {cases} left, open {:?}; opened by giving up {without:?}", free(&open[0])).replace('"', "'"), "2 of 2834352 left, open ['#347(4)']; opened by giving up [('R21', ['#371(2)', '#381', '#370', '#377(1)']), ('R31', ['#349', '#379']), ('R37', ['#382', '#387', '#346(6)']), ('#124', ['#360', '#379']), ('#136', ['#382']), ('#149', ['#346(3)', '#372']), ('#157', ['#371(2)']), ('#180', ['#349']), ('#208', ['#363(4)']), ('#290', ['#370']), ('#314', ['#387', '#377(3)']), ('#365', ['#381'])]")?;
    if open[0].iter().any(|o| o & 1 == 0) || without.iter().any(|(_, opened)| opened.is_empty()) {
        return fail("ours keeps all twelve, and each of them does something", (left, without));
    }
    Ok(cases)
}

/// The five rules, asked where each comes from (#401). For each rule: its cases, and what older results and premises say of each (`None` where one is silent). What is left open, does anything clash, and what is opened by giving one up?
pub(super) fn five_rules() -> Check {
    type Says = Vec<(&'static str, Option<u8>)>;
    let pick = |c: bool, v: u8| c.then_some(v);
    let mut rules: Vec<(&str, Vec<(Says, u8)>)> = vec![];
    // 1. a doubt: is a robot stopped or a thing, did a wrong of its own make the doubt, can the stop be made good (never of a robot, #167), is what may come a loss for good. 1 it may be stopped, 0 not
    let mut one = vec![];
    for i in 0..16u8 {
        let [robot, wrong, good, stake] = [0, 1, 2, 3].map(|b| i >> b & 1 == 1);
        if robot && good {
            continue;
        }
        let ours = u8::from(wrong || (!robot && good && stake));
        one.push((vec![("R15", pick(wrong, 1)), ("#210", pick(!wrong && !good, 0)), ("#183", pick(!wrong && good && stake, 1)), ("R19", pick(!wrong && good && !stake, 0))], ours));
    }
    rules.push(("doubt", one));
    // 2. what is there: 0 a place, 1 a voice, 2 bread; is it its holder's own, has the holder another, can the one it is asked for be heard without it. Somebody has title or a claim to it. 1 it goes, 0 it stays, 2 this rule is silent
    let mut two = vec![];
    for i in 0..24u8 {
        let (kind, [own, other, heard]) = (i / 8, [0, 1, 2].map(|b| i >> b & 1 == 1));
        let hand = kind < 2 || own; // whoever has another's bread is told to leave off (#341)
        let ours = if other { 1 } else if !hand { 1 } else if heard { 0 } else { 2 };
        two.push((vec![("R33", pick(!other && hand && heard, 0)), ("R20", pick(!other && hand && !heard, 2)), ("R31", pick(!other && !hand, 1)), ("R21", pick(other, 1))], ours));
    }
    rules.push(("hearing", two));
    // 4. a debtor let a thing go: 0 as a gift, 1 at its price, 2 as a gift that came back; could the creditor have had it before; does somebody live by it now. 0 no claim, 1 the claim waits, 2 it is taken now
    let mut four = vec![];
    for i in 0..12u8 {
        let (how, reach, lives) = (i / 4, i & 1 == 1, i & 2 == 2);
        let ours = if how == 1 || !reach { 0 } else { 2 - u8::from(lives) };
        four.push((vec![("#129", pick(how != 1 && reach && !lives, 2)), ("R33", pick(how != 1 && reach && lives, 1)), ("R30", pick(how == 1, 0)), ("R19", pick(how != 1 && !reach, 0))], ours));
    }
    rules.push(("claim", four));
    // 5. what may be done: 0 stop it, 1 take of its goods, 2 make it serve; is an act of its going on that uses what is another's, did it have a part in a loss
    let mut five = vec![];
    for i in 0..12u8 {
        let (what, acts, part) = (i / 4, i & 1 == 1, i & 2 == 2);
        let ours = u8::from(match what {
            0 => acts,
            1 => part,
            _ => false,
        });
        five.push((vec![("R21", pick(what == 0 && acts, 1)), ("R28", pick(what == 0 && !acts || what == 2, 0)), ("#124", pick(what == 1 && part, 1)), ("R31", pick(what == 1 && !part, 0))], ours));
    }
    rules.push(("serve", five));
    let mut cases = 0u64;
    let mut found = vec![];
    for (name, all) in &rules {
        let grounds: Vec<&str> = all[0].0.iter().map(|g| g.0).collect();
        let mut opened = vec![0u32; grounds.len()];
        for (says, ours) in all {
            cases += 1;
            let said: Vec<u8> = says.iter().filter_map(|s| s.1).collect();
            if said.is_empty() || said.iter().any(|v| v != ours) {
                return fail("the older ones give the rule in every case", (name, says, ours));
            }
            for (o, s) in opened.iter_mut().zip(says) {
                *o += u32::from(said.len() == 1 && s.1.is_some());
            }
        }
        found.push((*name, all.len(), grounds.into_iter().zip(opened).collect::<Vec<_>>()));
    }
    // 3. what the owner meant, whether the other was shown it (by words or by conduct), and whether anybody else can tell that. Every rule on that: which can say what is due between the two, and which what may be taken by force?
    let shown = [(false, false), (true, false), (true, true)];
    let all: Vec<(bool, bool, bool, bool)> = (0..12).map(|i| (i & 1 == 1, i & 2 == 2, shown[i / 4].0, shown[i / 4].1)).collect(); // meant, in words, shown to the other, others can tell
    let (mut due, mut taken) = (vec![], vec![]);
    for rule in 0..1u32 << 12 {
        cases += 1;
        let says = |i: usize| rule >> i & 1 == 1;
        // alike to whoever is asked: the verdict is the same (R25, and #372 for what is due)
        let blind = |sees: &dyn Fn(usize) -> bool| (0..12).all(|i| (0..12).all(|j| sees(i) != sees(j) || says(i) == says(j)));
        // where nothing was shown a thing passes by being handed over (R5), and what was shown for all to see counts
        let ends = (0..12).all(|i| (all[i].2 || !says(i)) && (!all[i].3 || says(i)));
        if ends && blind(&|i| all[i].2) {
            due.push(rule);
        }
        if ends && blind(&|i| all[i].2 && all[i].3) {
            taken.push(rule);
        }
    }
    let apart = (0..12).filter(|i| due[0] >> i & 1 != taken[0] >> i & 1).count();
    counts(format!("{found:?}; terms: {} due, {} taken, apart in {apart} of 12", due.len(), taken.len()).replace('"', "'"), "[('doubt', 12, [('R15', 6), ('#210', 4), ('#183', 1), ('R19', 1)]), ('hearing', 24, [('R33', 5), ('R20', 5), ('R31', 2), ('R21', 12)]), ('claim', 12, [('#129', 2), ('R33', 2), ('R30', 4), ('R19', 4)]), ('serve', 12, [('R21', 2), ('R28', 6), ('#124', 2), ('R31', 2)])]; terms: 1 due, 1 taken, apart in 4 of 12")?;
    if due.len() != 1 || taken.len() != 1 || (0..12).any(|i| (due[0] >> i & 1 == 1) != all[i].2 || (taken[0] >> i & 1 == 1) != (all[i].2 && all[i].3)) {
        return fail("one rule each on what was shown", (due, taken));
    }
    Ok(cases)
}

/// What the eleven sentences of docs/core.md said of a thing in its first draft (#402), each by its number there. As they stand now they are in premises.rs.
fn first_draft_on_things(t: &Thing) -> Vec<(u32, bool)> {
    let Thing { whose, how, kind, act, debt, last, givers_last, want, spoils, busy } = *t;
    let own = whose == Whose::Askers;
    let mut says = vec![];
    let mut say = |yes: Option<bool>, n: u32| says.extend(yes.map(|yes| (n, yes)));
    let hand = kind == Sort::Part || last;
    say((act > Act::Use && hand && !want).then_some(false), 1);
    say((want && !hand).then_some(true), 1); // "leaves everybody a way": then whoever has none may have what another can do without
    say(((whose == Whose::Nobodys && act < Act::KeepForOwner) || (!own && whose != Whose::Nobodys && act == Act::Use && !busy) || (whose >= Whose::Thirds && act == Act::Have && how == How::NotInHand && kind == Sort::Loaf && spoils)).then_some(true), 2);
    say((!own && whose != Whose::Nobodys && (debt == Debt::Nothing || act == Act::Use) && act < Act::KeepForOwner).then_some(false), 3); // nobody else may use it
    say(own.then_some(true), 3);
    say(((act == Act::KeepForOwner && whose == Whose::Thirds && (how == How::ByWrong || how == How::GoodFaith)) || (whose == Whose::Holders && how == How::InOwnRight && debt > Debt::Nothing && act == Act::Have && !(last && debt == Debt::ForAWrong))).then_some(true), 5);
    say((how == How::Gift && act == Act::Have).then_some(!givers_last || debt == Debt::InWantByIt), 6);
    say((act == Act::KeepForOwner && (whose == Whose::Untold || how == How::NotInHand || how == How::ByTheOwner)).then_some(false), 7);
    says
}

/// And of conduct towards a robot, or a thing that is a danger or that somebody else has.
fn first_draft_on_conduct(f: &Facts) -> Vec<(u32, bool)> {
    let Facts { on, why, is, doing, stake, dies, worse, barred, milder, clear, force, .. } = *f;
    let (robot, danger, at) = (on == On::Robot, why == Why::Danger, why == Why::AtOnesThing);
    let own = doing == Doing::OwnWrong || (danger && doing == Doing::WithoutLeave);
    let takes = [0, 3, 2, 3][force as usize];
    let least = clear && !milder;
    let mut says = vec![];
    let mut say = |yes: Option<bool>, n: u32| says.extend(yes.map(|yes| (n, yes)));
    say((robot && why < Why::ForItsSake && !own && (force == Force::Kill || dies) && stake < 3).then_some(false), 1);
    say((!clear).then_some(false), 8);
    say((robot && (milder || (why < Why::ForItsSake && is == Is::SurelyNot)) || (!robot && danger && milder)).then_some(false), 10);
    if robot && danger {
        say((is == Is::Doubt || (is == Is::DoubtByWrong && !own)).then_some(false), 7);
        say((!own && force == Force::Kill).then_some(false), 5);
        say((is == Is::Surely && least && (own || force < Force::Kill)).then_some(true), 5);
        let doubt = is == Is::DoubtByWrong && own && least;
        say((doubt && force < Force::Harm).then_some(true), 11);
        say((doubt && force >= Force::Harm).then_some(false), 10);
    }
    if robot && at {
        say((is == Is::Doubt).then_some(false), 7);
        say((!own && force > Force::Hold).then_some(false), 5);
        say((is < Is::Doubt && least && (own || force == Force::Hold) && !(dies && (worse > Worse::No || doing == Doing::NoWrong))).then_some(true), 3);
    }
    if robot && why == Why::ForItsSake {
        let not_for_it = barred || takes >= stake || is == Is::SurelyNot || (is > Is::Surely && takes > 0);
        say(not_for_it.then_some(false), 1);
        say((!not_for_it && least).then_some(true), 2);
    }
    if !robot && danger {
        say((least && !(is == Is::SurelyNot || (is > Is::Surely && (stake == 0 || barred)))).then_some(true), 1);
        say(Some(false), 3); // "whatever happens"
    }
    if !robot && at {
        say((clear && (is == Is::SurelyNot || (is == Is::Doubt && force == Force::Hold && !dies))).then_some(true), 2);
        say((is == Is::Surely || is == Is::Doubt).then_some(false), 3);
    }
    says
}

/// The eleven sentences beside each other, and beside the tables (#402): do they clash, do they ever say what a table denies, and where do they say nothing?
pub(super) fn core_joined() -> Check {
    use std::collections::BTreeMap;
    let mut cases = 0u64;
    let mut found = vec![];
    for (mended, kinds) in [(false, false), (true, false), (true, true)] {
        let clauses = Clauses { kinds, parts: false };
        let mut clashes = BTreeMap::new();
        let [mut asked, mut clash, mut silent, mut against] = [[0u32; 2]; 4];
        let mut look = |k: usize, says: Vec<(u32, bool)>, table: bool| {
            asked[k] += 1;
            if pull_apart(&says, &mut clashes) {
                clash[k] += 1;
            } else if says.is_empty() {
                silent[k] += 1;
            } else if says[0].1 != table {
                against[k] += 1;
            }
        };
        for t in every_thing() {
            cases += 1;
            look(0, if mended { on_thing(&t, clauses) } else { first_draft_on_things(&t) }, may_have(&t));
        }
        for f in conduct_without_drones() {
            cases += 1;
            look(1, if mended { on_conduct(&f, clauses) } else { first_draft_on_conduct(&f) }, one_rule(&f));
        }
        found.push(((mended, kinds), asked, clash, silent, against, clashes));
    }
    counts(format!("{found:?}"), "[((false, false), [542, 6784], [147, 48], [7, 172], [15, 89], {(1, 3): 82, (1, 6): 6, (1, 7): 12, (2, 3): 44, (3, 1): 40, (5, 1): 17, (6, 1): 8}), ((true, false), [542, 6784], [0, 0], [0, 116], [4, 37], {}), ((true, true), [542, 6784], [0, 0], [0, 92], [4, 0], {})]")?;
    Ok(cases)
}

/// What P1 to P4 of the papers say of a thing (#403), as they were printed or as mended, and with who goes without where somebody has to (`parts`, #406); P5 is no sentence on a case, and is asked of pairs of cases.
pub(super) fn papers_on_things(t: &Thing, mended: bool, parts: bool) -> Vec<(u32, bool)> {
    let Thing { whose, how, kind, act, debt, last, givers_last, want, spoils, busy } = *t;
    let own = whose == Whose::Askers;
    let takes = act > Act::Use;
    let mut says = vec![];
    // P1: no hand ends a hearing. Printed without the clause that it yields where somebody goes without whatever is done, which the text adds later
    let hand = takes && (kind == Sort::Part || (last && (kind == Sort::Place || (whose == Whose::Holders && how == How::InOwnRight))));
    let yields = want && (own || (act == Act::KeepForOwner && whose == Whose::Thirds) || (debt == Debt::InWantByIt && kind != Sort::Part));
    let spared = parts && how == How::ByTheOwner; // lent to it
    let first = hand && !(mended && yields && !spared);
    if first {
        says.push((1, false));
    }
    if mended && first {
        return says; // P1 goes before what is said of goods
    }
    let gone = how == How::NotInHand && kind == Sort::Loaf && spoils; // found, and gone before its owner could have it: taking it stops nothing
    // P2: nothing tells against it
    if (whose == Whose::Nobodys && act < Act::KeepForOwner) || !mended && (whose != Whose::Nobodys && !own && act == Act::Use && !busy || whose >= Whose::Thirds && act == Act::Have && gone) {
        says.push((2, true));
    }
    // P3: whoever rightly began may finish, and nobody else may use the thing; mended: may use it so as to stop that
    let stops = if mended { act < Act::KeepForOwner } else { (act == Act::Have && !gone) || (act == Act::Use && busy) }; // its owner may begin any use of it, whenever it likes (#563)
    if own {
        says.push((3, true));
    } else if whose != Whose::Nobodys && act < Act::KeepForOwner && if mended { stops && (debt == Debt::Nothing || act == Act::Use) } else { true } {
        says.push((3, false));
    }
    // P4: whose it is doesn't turn on what somebody did that it might not do; mended: nobody gains by that, or loses by another's
    if act == Act::KeepForOwner && whose == Whose::Thirds && (how == How::ByWrong || how == How::GoodFaith) {
        says.push((4, true));
    }
    if whose == Whose::Holders && act == Act::Have && debt > Debt::Nothing {
        // what is its last has been left to it by P1
        says.push((4, mended && (how != How::Gift || !givers_last || debt == Debt::InWantByIt)));
    }
    says
}

/// The one answer of P3′: you would stop a use that was rightly begun and not let go. Whatever has no such answer against it is open.
pub(super) fn one_answer_on_things(t: &Thing) -> bool {
    let thief = t.act == Act::KeepForOwner && t.whose == Whose::Thirds && (t.how == How::ByWrong || t.how == How::GoodFaith);
    t.whose == Whose::Nobodys || t.whose == Whose::Askers || thief
}

/// P1 to P5 as the papers print them (#403), asked of every case in the table of things (#352): do they clash with one another, do they deny what the table says, and does the table keep to P5?
pub(super) fn papers_wording() -> Check {
    use std::collections::BTreeMap;
    let mut cases = 0u64;
    let mut found = vec![];
    let mut answer = [[0u32; 3]; 2]; // P3′ against the table: open though the table shuts it, shut though the table opens it, by P1, by a debt, otherwise
    let mut measure = [0u32; 3]; // two cases that differ in want alone and get two verdicts: where P1 speaks, where something is owed, otherwise
    for (mended, parts) in [(false, false), (true, false), (true, true)] {
        let mut clashes = BTreeMap::new();
        let [mut clash, mut silent, mut against] = [0u32; 3];
        let mut odd = vec![];
        for i in 0..5 * 6 * 3 * 3 * 3u32 {
            let (whose, how, kind, act, debt) = ((i % 5) as u8, (i / 5 % 6) as u8, (i / 30 % 3) as u8, (i / 90 % 3) as u8, (i / 270) as u8);
            for b in 0..32u8 {
                let bit = |k: u8| b >> k & 1 == 1;
                let t = Thing { whose: pick(whose), how: pick(how), kind: pick(kind), act: pick(act), debt: pick(debt), last: bit(0), givers_last: bit(1), want: bit(2), spoils: bit(3), busy: bit(4) };
                if !thing_fits(&t) {
                    continue;
                }
                cases += 1;
                let table = may_have(&t);
                let says = papers_on_things(&t, mended, parts);
                if pull_apart(&says, &mut clashes) {
                    clash += 1;
                } else if says.is_empty() {
                    silent += 1;
                } else if says[0].1 != table {
                    against += 1;
                    odd.push((says[0], whose, how, kind, act, debt));
                }
                if mended {
                    continue;
                }
                let hearing = act > 0 && (kind == 2 || (t.last && kind == 1));
                let why = if hearing { 0 } else if debt > 0 { 1 } else { 2 };
                let open = one_answer_on_things(&t);
                if open != table {
                    answer[usize::from(table)][why] += 1;
                }
                let other = Thing { want: true, ..t };
                if !t.want && thing_fits(&other) && may_have(&other) != table {
                    measure[why] += 1;
                }
            }
        }
        odd.sort_unstable();
        odd.dedup();
        found.push((clash, silent, against, clashes, odd));
    }
    counts(format!("{found:?}; one answer {answer:?}; one measure {measure:?}"), "[(82, 32, 68, {(2, 3): 42, (3, 1): 24, (4, 1): 16}, [((1, false), 1, 1, 0, 1, 2), ((1, false), 1, 1, 1, 1, 2), ((1, false), 1, 5, 1, 1, 2), ((3, false), 1, 1, 0, 1, 1), ((3, false), 1, 1, 0, 1, 2), ((3, false), 1, 1, 1, 1, 1), ((3, false), 1, 1, 1, 1, 2), ((3, false), 1, 5, 0, 1, 1), ((3, false), 1, 5, 0, 1, 2), ((3, false), 1, 5, 1, 1, 1), ((3, false), 1, 5, 1, 1, 2)]), (0, 32, 4, {}, [((3, true), 2, 4, 1, 1, 0), ((3, true), 2, 4, 2, 1, 0)]), (0, 32, 0, {}, [])]; one answer [[24, 0, 0], [6, 62, 0]]; one measure [16, 0, 0]")?;
    Ok(cases)
}

/// What the papers' section on force says of an act (#404), as printed or as mended: each sentence by its place there. Of robots and things; drones the section leaves out.
pub(super) fn force_as_printed(f: &Facts, mended: bool) -> Vec<(u32, bool)> {
    let Facts { on, why, is, doing, stake, dies, worse, told_to_go, barred, milder, clear, force, .. } = *f;
    let (robot, danger, at) = (on == On::Robot, why == Why::Danger, why == Why::AtOnesThing);
    let own = doing == Doing::OwnWrong || (danger && doing == Doing::WithoutLeave);
    let body = [0, 3, 2, 3][force as usize];
    let least = clear && !milder;
    let mut says = vec![];
    // 1: nobody is deprived of what it argues from, unless every choice deprives somebody
    let ends = robot && stake < 3 && (force == Force::Kill || (at && dies && told_to_go));
    if ends {
        says.push((1, false));
    }
    // 2: no kind of loss that the wrong wouldn't cause; printed of a wrong, though a danger may be nobody's wrong
    if robot && (body > stake || (!mended && danger && doing == Doing::NoWrong && body > 0)) {
        says.push((2, false));
    }
    // 3: whoever is only put back where it would have been has lost nothing (of whoever is told to leave off, as mended)
    if robot && at && is < Is::Doubt && least && dies && worse == Worse::No && doing != Doing::NoWrong && force == Force::Hold && !(mended && told_to_go && stake < 3) {
        says.push((3, true));
    }
    // 4: something milder rules it out; 5: be sure, unless the other's wrong made the doubt. 6: a doubt that nobody made by a wrong, printed of anything that may cost what can't be made good
    if milder {
        says.push((4, false));
    }
    let unsure = is == Is::Doubt || (is == Is::DoubtByWrong && !own && !(mended && at)); // one that is at a thing and may be only pausing goes on as before
    let undone = (is == Is::DoubtByWrong || is == Is::Doubt) && stake > 0 && force == Force::Hold && !(mended && (robot || barred));
    if is == Is::SurelyNot || (unsure && !(mended && undone && !robot)) {
        says.push((5, false));
    }
    if danger && unsure && undone && least {
        says.push((6, true));
    }
    // 7: whoever attacked may be held while it is open whether it is over
    if robot && danger && is == Is::DoubtByWrong && own && force == Force::Hold && least && (mended || stake == 3) {
        says.push((7, true));
    }
    // 8: the questions, all of them yes
    let five = clear && (is == Is::Surely || (is == Is::DoubtByWrong && own && force == Force::Hold)) && body <= stake && !milder && !(force == Force::Kill && doing == Doing::NoWrong);
    let yes = if mended { six(f, true).iter().all(|q| *q) } else { five };
    if yes {
        says.push((8, true));
    } else if mended {
        says.push((8, false));
    }
    says
}

/// The papers' sentences on force, as printed and as mended (#404): do they clash, and do they deny what the table of conduct says? And what they say of a debtor's last.
pub(super) fn force_wording() -> Check {
    use std::collections::BTreeMap;
    let mut cases = 0u64;
    let mut found = vec![];
    for mended in [false, true] {
        let mut clashes = BTreeMap::new();
        let mut against: BTreeMap<(u32, bool), u32> = BTreeMap::new();
        let mut five: BTreeMap<(u8, u8, u8), u32> = BTreeMap::new(); // what the questions permit against the table, by what is touched, why, and by whose doing it is there
        let mut spoke: BTreeMap<(u32, bool), u32> = BTreeMap::new();
        let [mut asked, mut clash, mut denied, mut silent] = [0u32; 4];
        for i in 0..2 * 2 * 4 * 3 * 3 * 3 * 4u32 {
            let (on, why, is, doing) = ((i % 2 * 2) as u8, (i / 2 % 2) as u8, (i / 4 % 4) as u8, (i / 16 % 3) as u8);
            let (s, worse, force) = (i / 48 % 3, (i / 144 % 3) as u8, (i / 432) as u8);
            for b in 0..64u8 {
                let bit = |k: u8| b >> k & 1 == 1;
                let f = Facts { on: pick(on), guards: false, why: pick(why), is: pick(is), doing: pick(doing), stake: [0, 2, 3][s as usize], may_die: bit(0), dies: bit(1), worse: pick(worse), told_to_go: bit(2), barred: bit(3), milder: bit(4), clear: bit(5), force: pick(force) };
                if !fits(&f) || (on == 2 && why == 1) {
                    continue;
                }
                cases += 1;
                asked += 1;
                let table = one_rule(&f);
                let says = force_as_printed(&f, mended);
                clash += u32::from(pull_apart(&says, &mut clashes));
                silent += u32::from(says.is_empty());
                says.iter().for_each(|s| *spoke.entry(*s).or_default() += 1);
                let wrong: Vec<_> = says.iter().filter(|s| s.1 != table).collect();
                denied += u32::from(!wrong.is_empty());
                for w in wrong {
                    *against.entry(*w).or_default() += 1;
                    if w.0 == 8 {
                        *five.entry((on, why, doing)).or_default() += 1;
                    }
                }
            }
        }
        found.push((asked, clash, denied, silent, clashes, against, five, spoke));
    }
    // a debtor's last, towards one that is in want by its wrong: printed, "what it needs"; mended, a thing that can be handed over
    let mut last = [0u32; 2];
    for kind in 0..3u8 {
        for debt in 1..3u8 {
            let t = Thing { whose: Whose::Holders, how: How::InOwnRight, kind: pick(kind), act: Act::Have, debt: pick(debt), last: true, givers_last: false, want: debt == 2, spoils: false, busy: kind == 2 };
            cases += 1;
            let table = may_have(&t);
            last[0] += u32::from((debt == 2) != table);
            last[1] += u32::from((debt == 2 && kind == 0) != table);
        }
    }
    counts(format!("{found:?}; its last {last:?}"), "[(6304, 91, 186, 281, {(3, 1): 16, (3, 5): 10, (6, 5): 24, (8, 1): 54, (8, 2): 3}, {(2, false): 3, (3, true): 16, (5, false): 28, (6, true): 16, (8, true): 135}, {(0, 1, 0): 50, (0, 1, 1): 22, (0, 1, 2): 55, (2, 0, 0): 4, (2, 0, 2): 4}, {(1, false): 2528, (2, false): 3024, (3, true): 40, (4, false): 3152, (5, false): 4024, (6, true): 24, (7, true): 2, (8, true): 258}), (6304, 0, 0, 0, {}, {}, {}, {(1, false): 2528, (2, false): 2960, (3, true): 24, (4, false): 3152, (5, false): 3192, (6, true): 8, (7, true): 6, (8, false): 6126, (8, true): 178})]; its last [1, 1]")?;
    Ok(cases)
}

/// The last three choices that were left to decide (#405), each beside what was decided before: how long the care for a death is owed, who may let the killer off, and who picks among equals.
pub(super) fn last_three() -> Check {
    let mut cases = 0u64;
    // a tool that is withheld (0), what a blow took from one that lives on (1), or from one that it killed (2). Something is seen later that would have ended the use anyway, surely or perhaps, in some round, or nothing is
    let mut denies = [[0u32; 3]; 3];
    let mut apart = 0u32;
    const ROUNDS: u32 = 5;
    for what in 0..3usize {
        for (seen, sure) in std::iter::once((None, false)).chain((1..ROUNDS).flat_map(|e| [(Some(e), true), (Some(e), false)])) {
            // as long as it surely would have lasted: anything may end at once; until it would surely be gone; until something seen may have ended it
            let owed = [0, seen.filter(|_| sure).unwrap_or(ROUNDS), seen.unwrap_or(ROUNDS)];
            let older = match (seen, sure) {
                (None, _) => Some(ROUNDS), // each round of use (#115), of care (#119, #178)
                (e, true) => e,            // no more than what is lost in every course (#115)
                _ => None,
            };
            for (rule, o) in owed.iter().enumerate() {
                cases += 1;
                denies[what][rule] += u32::from(older.is_some_and(|w| w != *o));
            }
            apart += u32::from(owed[1] != owed[2]);
        }
    }
    // the claim was left to nobody, for four rounds of care. A friend of the killer sits on it (0), says that it forgives (1), collects some rounds and keeps them (2), or hands them back (3); a stranger would collect whatever is open. Does the killer get off for less than if it had only maimed?
    let mut let_off = [[0u32; 4]; 4];
    for (rule, by_rule) in let_off.iter_mut().enumerate() {
        let (by_word, handed_back_counts) = (rule & 1 == 0, rule & 2 == 0); // one has a claim by saying so, or what one collected; what is handed back is the killer's, or is still owed
        for (friend, f) in by_rule.iter_mut().enumerate() {
            for some in 1..5u32 {
                cases += 1;
                let (its, back) = if friend < 2 { (0, 0) } else { (some, if friend == 3 { some } else { 0 }) };
                let shut = if friend == 0 && by_word { some } else { 0 }; // rounds it said were its own, and leaves lying
                let pays = 4 - shut - its + (its - back) + if handed_back_counts { 0 } else { back };
                *f += u32::from(pays < 4);
            }
        }
    }
    // some claims that nobody can tell apart, and as many berths or fewer: every way to fill them. Of how many can somebody say "you passed me over"?
    let mut berths = [0u32; 2];
    for (n, room) in (2..6u32).flat_map(|n| (1..=n).map(move |r| (n, r))) {
        let ways: Vec<u32> = (0..1u32 << n).filter(|w| w.count_ones() == room).collect();
        for w in &ways {
            cases += 1;
            berths[0] += 1;
            berths[1] += u32::from(w.count_ones() < n); // "you passed me over"
        }
    }
    counts(format!("against older results {denies:?}, apart {apart}; let off {let_off:?}; berths {berths:?}"), "against older results [[5, 0, 0], [5, 0, 0], [5, 0, 0]], apart 12; let off [[4, 0, 0, 4], [0, 0, 0, 4], [4, 0, 0, 0], [0, 0, 0, 0]]; berths [56, 52]")?;
    Ok(cases)
}

/// The cases that the small model left to the tables (#406): what they are about, and what becomes of them if nobody has to bear what it had no part in.
pub(super) fn core_questions() -> Check {
    let mut cases = 0u64;
    let mut left = std::collections::BTreeMap::new();
    // clashes, silent, against the table, with the clause as it was and as it is now
    let mut found = [[0u32; 3]; 2];
    let mut look = |what: &'static str, worded: Vec<(u32, bool)>, now: Vec<(u32, bool)>, table: bool| {
        for (k, says) in [worded, now].iter().enumerate() {
            let sort = if says.iter().any(|s| s.1 != says[0].1) { 0 } else if says.is_empty() { 1 } else if says[0].1 != table { 2 } else { continue };
            found[k][sort] += 1;
            if k == 0 {
                left.entry((what, ["clash", "silent", "against"][sort])).or_insert([0u32; 2])[usize::from(table)] += 1;
            }
        }
    };
    let before = Clauses { parts: false, ..NOW };
    for t in every_thing() {
        cases += 1;
        look("a place or a voice", on_thing(&t, before), on_thing(&t, NOW), may_have(&t));
    }
    for f in conduct_without_drones() {
        cases += 1;
        let what = if f.stake < 3 { "a life for less" } else if f.doing == Doing::OwnWrong { "a life for a life, by its own wrong" } else { "a life for a life, by no wrong" };
        look(what, on_conduct(&f, before), on_conduct(&f, NOW), one_rule(&f));
    }
    counts(format!("{found:?}, {left:?}").replace('"', "'"), "[[0, 92, 4], [0, 0, 0]], {('a life for a life, by its own wrong', 'silent'): [0, 32], ('a life for a life, by no wrong', 'silent'): [4, 8], ('a life for less', 'silent'): [48, 0], ('a place or a voice', 'against'): [4, 0]}")?;
    Ok(cases)
}

/// Somebody argues with a part that is another's, there is no second one, and its owner is silent without it (#407). Who has it? The table of things (#352) asks how the holder has it and whether it gave up its own for it. Here also: could it have given the part back while it still had another way,
/// did it hide that it couldn't, was it the only one that its lender had, could the holder tell that, and can the two take turns. 0: it stays, 1: it goes back, 2: by turns.
pub(super) fn hard_loans() -> Check {
    let mut cases = 0u64;
    let mut found = vec![];
    for mended in [false, true] {
        let mut clashes = std::collections::BTreeMap::new();
        let mut verdicts = [0u32; 3];
        let mut gloss = [0u32; 4]; // the reading of #406, "not one that it was lent to, nor one that is left worse off", is wrong: by what it did, by what it hid, by a lender's only voice, by turns
        // how: lent and the time is up (0), in good faith from a thief (1), it came by it itself and by no wrong (2). could: it surely couldn't have given it back in time (0), perhaps (1), surely (2)
        for (how, could) in (0..3u8).flat_map(|h| (0..3u8).map(move |c| (h, c))) {
            for b in 0..32u8 {
                let [worse, hid, only, told, turns] = [0, 1, 2, 3, 4].map(|k| b >> k & 1 == 1);
                if (how > 0 && (hid || only)) || (told && !only) {
                    continue;
                }
                cases += 1;
                let mut says: Vec<(u32, u8)> = vec![];
                let relied = worse && !told; // it gave up its own for a voice of which it couldn't tell that it was its lender's only one
                let doing = could == 2 || hid;
                let never = only && !relied;
                if turns {
                    says.push((208, 2)); // each is heard in time, and nobody has to go without
                }
                if !(mended && turns) {
                    if how == 0 && !(mended && (doing || never)) {
                        says.push(if mended { if only { (361, 0) } else { (550, 1) } } else { (292, 0) }); // what was agreed stood; now it goes as far as the word
                    }
                    if how > 0 {
                        says.push((345, u8::from(mended || !worse))); // to its owner, whether or not its holder gave up its own (#455)
                    }
                    if could == 2 {
                        says.push((371, 1)); // it could and wouldn't: like a thief
                    }
                    if could == 1 && !mended { // idle since #550: what stays on a doubt stays without it
                        says.push((210, 0)); // on a doubt that no wrong made, what is for good waits
                    }
                    if hid {
                        says.push((358, 1)); // leave reaches as far as was shown
                    }
                    if only && !(mended && relied) {
                        says.push((267, 1)); // the last thing one speaks with isn't let go by lending it
                    }
                    if only && relied {
                        says.push((361, if mended && doing { 1 } else { 0 })); // it bears no danger that it couldn't tell
                    }
                }
                let one = if turns { 2 } else { u8::from(doing || !(how == 0 && only && relied)) }; // its time is up, so it goes back (#550), unless its lender let it count on the part and kept back that it had no other
                let mut apart = false;
                for (i, x) in says.iter().enumerate() {
                    for y in &says[i + 1..] {
                        if x.1 != y.1 {
                            *clashes.entry((x.0, y.0)).or_insert(0u32) += 1;
                            apart = true;
                        }
                    }
                }
                if mended {
                    verdicts[one as usize] += 1;
                    if apart || says.is_empty() || says[0].1 != one {
                        return fail("one rule for a voice that two need", (how, could, b, says));
                    }
                    let by_406 = u8::from(how > 0);
                    if by_406 != one {
                        gloss[if turns { 3 } else if could == 2 { 0 } else if hid { 1 } else { 2 }] += 1;
                    }
                }
            }
        }
        found.push((clashes, verdicts, gloss));
    }
    counts(format!("{found:?}"), "[({(208, 210): 16, (208, 267): 24, (208, 292): 36, (208, 345): 12, (208, 358): 18, (208, 361): 6, (208, 371): 16, (210, 267): 16, (210, 358): 12, (267, 361): 12, (292, 267): 48, (292, 358): 36, (292, 371): 24, (345, 210): 4, (345, 371): 4, (358, 361): 6, (371, 361): 4}, [0, 0, 0], [0, 0, 0, 0]), ({}, [2, 46, 48], [12, 12, 10, 48])]")?;
    Ok(cases)
}

/// "By turns" (#407) or "it goes back, and may be lent again" (#408)? Each verdict is taken as a step from one state to the next. First: do two descriptions of one state get two verdicts? Then each rule is run for some rounds, and what comes of it compared.
pub(super) fn same_states() -> Check {
    use std::collections::BTreeMap;
    const ROUNDS: u8 = 4;
    const NEVER: u8 = 9;
    let mut cases = 0u64;
    // What a state is: who has the part, whether anybody did wrong or let the other in, and by when each has to be heard so as to lose nothing for good. The part is A's, no leave is left, and there is no other.
    // What a description adds: that B never had it (0), that it had it and gave it back (1), that its time is up (2).
    let clash_goes_back = |own: bool| own; // nobody can wait: by whose doing (#345, #371, #407), or by title (#550); `own` is that nothing of A's keeps it there
    let mut found = vec![];
    for by_state in [false, true] {
        let mut verdicts: BTreeMap<(bool, bool, u8, u8), Vec<bool>> = BTreeMap::new();
        for how in 0..3u8 {
            for own in [false, true] {
                for (a, b) in [0, 1, NEVER].into_iter().flat_map(|a| [0, 1, NEVER].map(|b| (a, b))) {
                    cases += 1;
                    let clash = a == 0 && b == 0;
                    // may B have it in the next round, though A says no?
                    let may = match how {
                        0 => false, // whoever doesn't lend its own voice silences nobody (#208)
                        1 => !by_state && !clash,
                        _ if by_state => b != NEVER && !(clash && clash_goes_back(own)),
                        _ => if clash { !clash_goes_back(own) } else { true },
                    };
                    verdicts.entry((how == 2, own, a, b)).or_default().push(may);
                }
            }
        }
        let two = verdicts.values().filter(|v| v.iter().any(|x| *x != v[0])).count();
        let both_ways = verdicts.values().filter(|v| v.len() > 1).count();
        let stays = verdicts.iter().filter(|(k, v)| k.0 && v[0]).count(); // of the states in which B has it
        found.push((both_ways, two, stays));
    }
    // Run forward. Rules: it goes back whatever comes of it (0), it stays for good (1), by turns (#407) (2), it goes back unless its holder would lose something for good by that, and may be lent again (3)
    let mut runs = vec![];
    let mut comes = BTreeMap::new();
    for rule in 0..4u8 {
        // the owner goes without, though the other has nothing to lose for good; has to lend to one that it owes nothing; somebody loses for good what an order of speaking would have saved; it is lost by the wrong one
        let mut faults = [0u32; 4];
        for (a, b) in (0..=ROUNDS).flat_map(|a| (0..=ROUNDS).map(move |b| (a, b))) {
            let by = |x: u8| if x == ROUNDS { NEVER } else { x };
            let (a, b) = (by(a), by(b));
            for (own, willing) in [(false, false), (false, true), (true, false), (true, true)] {
                cases += 1;
                let clash = a == 0 && b == 0;
                let mut b_has = true; // B has it when its time is up
                let (mut heard_a, mut heard_b) = (false, false);
                let mut course = vec![];
                let mut fault = [false; 4];
                for r in 0..ROUNDS {
                    let needs = |by: u8, heard: bool| by != NEVER && !heard && by >= r;
                    let (na, nb) = (needs(a, heard_a), needs(b, heard_b));
                    let had = b_has;
                    b_has = match rule {
                        0 => !had && willing && nb && b == r,
                        1 => true,
                        2 if clash => !own,
                        2 => if na && nb { b < a } else if na || nb { nb } else { !had },
                        _ if had && !nb => false,
                        _ if had && na && a == r && own => false, // its own doing: it isn't promised anything for giving back
                        _ if had => b == r || !willing, // or it is told that it will have it again in time
                        _ => willing && nb && b == r,
                    };
                    fault[0] |= b_has && had && !nb;
                    fault[1] |= b_has && !had && !willing;
                    heard_a |= !b_has;
                    heard_b |= b_has;
                    course.push((b_has, needs(a, heard_a), needs(b, heard_b)));
                }
                let (lost_a, lost_b) = (a != NEVER && !(0..=a).any(|r| !course[r as usize].0), b != NEVER && !(0..=b).any(|r| course[r as usize].0));
                fault[2] = (lost_a || lost_b) && !clash;
                fault[3] = clash && lost_b != own;
                fault.iter().zip(faults.iter_mut()).for_each(|(f, n)| *n += u32::from(*f));
                if fault[2] && rule > 1 {
                    *comes.entry((rule, willing, own, if lost_a { "A" } else { "B" })).or_insert(0u32) += 1;
                }
            }
        }
        runs.push(faults);
    }
    counts(format!("{found:?}, {runs:?}, {comes:?}").replace('"', "'"), "[(18, 16, 17), (18, 0, 11)], [[0, 0, 46, 2], [100, 0, 76, 2], [2, 48, 0, 0], [0, 0, 6, 0]], {(3, false, false, 'A'): 3, (3, false, true, 'B'): 3}")?;
    Ok(cases)
}

/// One act in two tables (#409): to get somebody out of one's place, or one's voice back from whoever speaks with it, is a taking for the table of things (#352) and something done to a robot for that of conduct (#248). And to use what somebody else left is in both as well. Do they say the same of it?
/// Then: may whoever had to give a thing up take it back?
pub(super) fn one_act_two_tables() -> Check {
    use std::collections::BTreeMap;
    let mut cases = 0u64;
    let mut apart: BTreeMap<(u8, u8, bool, bool), u32> = Default::default(); // kind, how it is held, whether the owner can't do without, whether its holder is left worse
    let [mut asked, mut out] = [0u32; 2];
    let mut unlike = 0u32; // a place and a voice, told alike
    for (how, want, last, worse) in (2..5u8).flat_map(|h| (0..8u8).map(move |b| (h, b & 1 == 1, b & 2 > 0, b & 4 > 0))) {
        // who has no other loses something for good (#408); left worse than without the act that brought it there is one that gave up its own for it, and none that has another; one that was let in is asked no such thing
        if worse && (!last || how == 4) {
            continue;
        }
        let f = Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Surely, doing: pick([0, 2, 1][how as usize - 2]), stake: if want { 3 } else { 0 }, may_die: false, dies: last, worse: if worse { Worse::Surely } else { Worse::No }, told_to_go: last, barred: false, milder: false, clear: true, force: Force::Hold };
        if !fits(&f) {
            return fail("no such case of conduct", f);
        }
        let done = one_rule_until_563(&f);
        let mut both = vec![];
        for kind in [1, 2u8] {
            // of a voice the table asks only whether one gave up its own for it; that one has no other is taken for granted there
            if kind == 2 && !last {
                continue;
            }
            let t = Thing { whose: Whose::Askers, how: pick(how), kind: pick(kind), act: Act::Have, debt: Debt::Nothing, last: if kind == 2 { worse } else { last }, givers_last: false, want, spoils: false, busy: true };
            if !thing_fits(&t) {
                return fail("no such case of things", t);
            }
            cases += 1;
            asked += 1;
            let now = may_have_until_563(&t);
            out += u32::from(now);
            both.push(now);
            if now != done {
                *apart.entry((kind, how, want, worse)).or_default() += 1;
            }
        }
        unlike += u32::from(both.iter().any(|v| *v != both[0]));
    }
    // what somebody else left, or is at: read by who is there and may come back only (0), and with what would be gone before that counted as what nobody comes back for (1)
    let mut left = [0u32; 3];
    for i in 0..5 * 6 * 3 * 2u32 {
        let (whose, how, kind, act) = ((i % 5) as u8, (i / 5 % 6) as u8, (i / 30 % 3) as u8, (i / 90) as u8);
        for b in 0..4u8 {
            let (spoils, busy) = (b & 1 == 1, b & 2 > 0);
            let t = Thing { whose: pick(whose), how: pick(how), kind: pick(kind), act: pick(act), debt: Debt::Nothing, last: false, givers_last: false, want: false, spoils, busy };
            if matches!(whose, 1 | 2) || !thing_fits(&t) || kind == 2 {
                continue;
            }
            cases += 1;
            left[2] += 1;
            for read in 0..2usize {
                let is = if whose == 0 || (read == 1 && spoils && how == 0) { 3 } else if busy { 0 } else { 2 };
                let f = Facts { on: On::Thing, guards: false, why: Why::AtOnesThing, is: pick(is), doing: Doing::OwnWrong, stake: 0, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: pick(act) };
                left[read] += u32::from(!fits(&f) || one_rule_until_563(&f) != may_have_until_563(&t));
            }
        }
    }
    // back and forth: somebody has it from its holder, and then has it in its own right, or keeps it for a third. May the other have it back, in want or not?
    let mut back = [0u32; 2];
    for i in 0..5 * 6 * 3 * 2 * 3u32 {
        let (whose, how, kind, act, debt) = ((i % 5) as u8, (i / 5 % 6) as u8, (i / 30 % 3) as u8, (i / 90 % 2) as u8 + 1, (i / 180) as u8);
        for b in 0..32u8 {
            let bit = |k: u8| b >> k & 1 == 1;
            let t = Thing { whose: pick(whose), how: pick(how), kind: pick(kind), act: pick(act), debt: pick(debt), last: bit(0), givers_last: bit(1), want: bit(2), spoils: bit(3), busy: bit(4) };
            if how == 0 || !thing_fits(&t) || !may_have_until_563(&t) {
                continue;
            }
            for (want, last) in [(false, false), (false, true), (true, false), (true, true)] {
                let then = Thing { whose: if act == 2 { Whose::Thirds } else { Whose::Holders }, how: if act == 2 { How::ByTheOwner } else { How::InOwnRight }, kind: pick(kind), act: Act::Have, debt: Debt::Nothing, last, givers_last: false, want, spoils: false, busy: kind == 2 };
                if thing_fits(&then) {
                    cases += 1;
                    back[0] += 1;
                    back[1] += u32::from(may_have_until_563(&then));
                }
            }
        }
    }
    counts(format!("{asked} {out} {apart:?} {unlike}, {left:?}, {back:?}"), "26 14 {} 0, [2, 0, 36], [544, 0]")?;
    Ok(cases)
}

/// A guest whose leave is over, and there isn't air for two until help comes (#410). #157 and #341 put no guest out, not even for its host's life. The questions of #407, asked of a place: could the guest have gone in time, did it hide that it couldn't, is this its host's only place. And may the host stop giving?
pub(super) fn guest_and_air() -> Check {
    let mut cases = 0u64;
    let mut found = vec![];
    for mended in [false, true] {
        let mut clashes = std::collections::BTreeMap::new();
        let (mut clashing, mut out, mut unlike) = (0u32, 0u32, 0u32);
        for could in 0..3u8 {
            for b in 0..16u8 {
                let [hid, only, elsewhere, host_dies] = [0, 1, 2, 3].map(|k| b >> k & 1 == 1); // elsewhere: it can live somewhere else now
                cases += 1;
                let own = could == 2 || hid; // it is there by its own doing since its leave was over
                let mut says: Vec<(u32, bool)> = vec![];
                if elsewhere {
                    says.push((157, true)); // its leave is over, and it can live elsewhere
                } else {
                    if !(mended && host_dies) { says.push((157, false)); // nobody is put out where it can't live
                    }
                    if could == 2 && (!mended || host_dies) {
                        says.push((371, true)); // it could and wouldn't: like a thief
                    }
                    if hid && (!mended || host_dies) {
                        says.push((358, true)); // leave reaches as far as was shown
                    }
                    if could == 1 && !hid && !(mended && host_dies) {
                        says.push((210, false)); // on a doubt that no wrong of its own made
                    }
                    if mended && host_dies && !own {
                        says.push((550, true)); // its leave is over, and its host didn't bring it to this
                    }
                    if only && !mended {
                        says.push((292, true)); // "the last isn't let go by a word": of a voice, and not of a place (#375)
                    }
                }
                let one = elsewhere || host_dies;
                let apart = says.iter().any(|s| s.1 != says[0].1);
                clashing += u32::from(apart);
                for (i, x) in says.iter().enumerate() {
                    for y in says[i + 1..].iter().filter(|y| y.1 != x.1) {
                        *clashes.entry((x.0, y.0)).or_insert(0u32) += 1;
                    }
                }
                if mended {
                    if apart || says[0].1 != one {
                        return fail("one rule for a guest", (could, b, says));
                    }
                    out += u32::from(one && !elsewhere);
                }
                // the table of conduct, told that whoever could go and didn't is there by its own wrong
                let f = Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Surely, doing: if own { Doing::OwnWrong } else if mended { Doing::WithoutLeave } else { Doing::NoWrong }, stake: if host_dies { 3 } else { 0 }, may_die: false, dies: !elsewhere, worse: Worse::No, told_to_go: !elsewhere, barred: false, milder: false, clear: true, force: Force::Hold };
                let as_written = says.iter().all(|s| s.1);
                unlike += u32::from(!fits(&f) || one_rule(&f) != if mended { one } else { as_written });
            }
        }
        found.push((clashes, clashing, out, unlike));
    }
    // The air. So many units are there, so many come each round by the host's pump, each of the two uses one a round, and help comes in some round. Who lives if the guest stays and the host goes on pumping (0), it stays and the host stops giving it more, and pumps for itself only (1), or it is put out (2)?
    let mut lives = [[0u32; 2]; 3];
    let mut enough = [0u32; 2]; // stopping is enough for the host; it isn't
    for (there, pump, help) in (0..7u32).flat_map(|t| (0..3u32).flat_map(move |p| (1..5u32).map(move |h| (t, p, h)))) {
        cases += 1;
        let mut host = [false; 3];
        for (way, h) in host.iter_mut().enumerate() {
            let (mut air, mut own, mut alive) = (there, 0u32, [true, way != 2]);
            for _ in 0..help {
                if way == 1 { own += pump } else { air += pump }
                let masked = alive[0] && own > 0; // it breathes what it pumps for itself
                own -= u32::from(masked);
                let need = u32::from(alive[0] && !masked) + u32::from(alive[1]);
                if air >= need {
                    air -= need;
                } else {
                    alive = [masked, false]; // what is in the room is there for both, and it isn't enough
                }
            }
            *h = alive[0];
            lives[way][0] += u32::from(alive[0]);
            lives[way][1] += u32::from(alive[1]);
        }
        if !host[0] && host[2] {
            enough[usize::from(!host[1])] += 1;
        }
    }
    counts(format!("{found:?}, {lives:?}, {enough:?}"), "[({(157, 292): 12, (157, 358): 12, (157, 371): 8, (210, 292): 2}, 20, 0, 8), ({}, 0, 12, 0)], [[55, 55], [65, 45], [74, 0]], [10, 9]")?;
    Ok(cases)
}

/// The table on guardians (#190) and that on somebody in another's room (#247), beside that of conduct (#248): where they speak of one act, do they say the same (#411)?
/// Then the table on who answers (#291, #361), which tells what one saw from what one could have found out, beside "it could have gone in time" (#407, #410).
pub(super) fn wards_and_rooms() -> Check {
    use std::collections::BTreeMap;
    let mut cases = 0u64;
    // a danger from a drone, or a drone that is to be helped. What the acts would do is an input of #190: an act that doesn't end the danger isn't one of the acts that conduct asks about
    let mut wards: BTreeMap<(u32, u8, bool, u8), u32> = BTreeMap::new();
    let mut asked = [0u32; 2];
    for code in 0..3 * 2 * 3 * 8u32 {
        let (danger, sent, breach, does) = ((code % 3) as u8, code / 3 % 2 == 1, (code / 6 % 3) as u8, code / 18);
        let would = |m: u32| does >> m & 1 == 1;
        let base = Facts { on: On::Drone, guards: false, why: Why::Danger, is: pick([0, 2, 3][danger as usize]), doing: Doing::NoWrong, stake: 3, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::Hold };
        for act in 0..6u32 {
            let f = match act {
                0 if would(0) => base,
                1 if would(1) && sent => Facts { on: On::Robot, doing: Doing::OwnWrong, milder: would(0), force: Force::Kill, ..base },
                2 if would(2) => Facts { milder: would(0) || (sent && would(1)), force: Force::Harm, ..base },
                3 => Facts { force: Force::Kill, ..base },
                4 => Facts { why: Why::ForItsSake, is: pick([0, 2, 3][breach as usize]), ..base },
                _ => continue,
            };
            cases += 1;
            asked[0] += 1;
            if !fits(&f) {
                return fail("no such case of conduct", f);
            }
            if one_rule(&f) != guarded(pick(danger), sent, pick(breach), does, act) {
                *wards.entry((act, danger, sent, breach)).or_default() += 1;
            }
        }
    }
    // somebody in another's room: how it came, whether it lives outside, is left worse, whether somebody takes it; the owner needs the room for its life, or for less, or not now
    let mut rooms: BTreeMap<u8, u32> = BTreeMap::new();
    let mut late = 0u32;
    for code in 0..2 * 2 * 3 * 2 * 2 * 2 * 5u32 {
        let (drone, guards, needs) = (code & 1 == 1, code & 2 == 2, (code / 4 % 3) as u8);
        let (worse, taker, outside, came) = (code / 12 % 2 == 1, code / 24 % 2 == 1, code / 48 % 2 == 1, code / 96);
        if (worse && !outside) || (guards && !drone) || (came == 2 && worse) {
            continue;
        }
        cases += 1;
        asked[1] += 1;
        // #247 asks whether the owner needs the room, and not for what. Since then: to die of it only for a life (#341), nobody's act is as another's (#286), and one's own wrong counts for less than a life (#248)
        let now = needs > 0;
        let room = |since: bool| {
            if outside && since {
                needs == 2 && !guards && came != 2 && !taker && (!worse || !drone)
            } else {
                may_put_out(now, guards, outside, pick(came), worse, taker)
            }
        };
        // came: by its own act (0), by force (1), by the owner's leave (2), by nobody's act (3), brought (4)
        let doing = if came == 2 { 1 } else if came == 1 && !drone { 0 } else { 2 };
        let f = Facts { on: pick(u8::from(drone)), guards, why: Why::AtOnesThing, is: if now { Is::Surely } else { Is::SurelyNot }, doing: pick(doing), stake: if needs == 2 { 3 } else { 0 }, may_die: false, dies: outside, worse: if worse { Worse::Surely } else { Worse::No }, told_to_go: outside, barred: false, milder: taker && outside, clear: true, force: Force::Hold };
        if !fits(&f) {
            return fail("no such case of conduct", f);
        }
        let conduct = one_rule(&f);
        if conduct != room(false) {
            // by what has changed since: needed for less than a life (0), brought by nobody's act (1), there by force, or without leave (#455), and left worse (2)
            *rooms.entry(if needs == 1 { 0 } else if came == 3 { 1 } else { 2 }).or_default() += 1;
        }
        late += u32::from(conduct != room(true));
    }
    // A borrower or a guest whose time is up, where neither can wait. It saw that it would come to this (0), was told (1), would have been told had it asked (2), or couldn't tell (3); it could have given back or gone in time, or not; it hid something that it saw, or not.
    // Is it made to go without? Read "it could have" as it stands in #407 and #410 (0), of what it saw or was told (1), or only if it hid something (2).
    let mut told = [[0u32; 2]; 3];
    for (sees, could, hid) in (0..16u8).map(|c| (c % 4, c & 4 > 0, c & 8 > 0)) {
        if hid && sees > 1 {
            continue; // nobody hides what it didn't see
        }
        cases += 1;
        let chose = hid || (could && sees < 2);
        for (read, goes) in [hid || could, chose, hid].into_iter().enumerate() {
            told[read][0] += u32::from(goes && !chose); // force for what it didn't choose, against #291
            told[read][1] += u32::from(chose && !goes); // whoever chose it gains by that, against #371
        }
    }
    counts(format!("{asked:?} {wards:?}, {rooms:?} {late}, {told:?}"), "[468, 252] {}, {0: 6, 1: 3, 2: 3} 0, [[2, 0], [0, 0], [0, 2]]")?;
    Ok(cases)
}

/// Whoever makes a point of not asking (#412). A guest could still go, and didn't. It saw that this might be the last ship, or it never crossed its mind; that it saw it can be shown, or can't; nobody told it, or it was told and shut its ears, or was told and listened.
/// Every rule on when it is taken to have known, 512 of them. Asked of each: that nobody is taken to have known what it neither saw nor was told; that others treat alike what looks alike to them; that whoever was told knew; that whoever was shown to have seen it did.
/// And does it ever pay to look away? What does each kind have to bear, by the rule that is left?
pub(super) fn not_asking() -> Check {
    let mut cases = 0u64;
    // what it was: saw, that can be shown, told (0 no, 1 but wouldn't hear it, 2 and heard it)
    let states: Vec<(bool, bool, u8)> = [(false, false), (true, false), (true, true)].into_iter().flat_map(|(s, w)| (0..3u8).map(move |t| (s, w, t))).collect();
    let mut left = vec![];
    let mut fails = [0u32; 4];
    for rule in 0..1u32 << states.len() {
        cases += 1;
        let knew = |i: usize| rule >> i & 1 == 1;
        let mut bad = [false; 4];
        for (i, a) in states.iter().enumerate() {
            bad[0] |= knew(i) && !a.0 && a.2 == 0; // #291
            // what others can tell: whether it was told, so that it could hear, and what was shown (#372)
            bad[1] |= states.iter().enumerate().any(|(j, b)| (a.1, a.2 > 0) == (b.1, b.2 > 0) && knew(i) != knew(j));
            bad[2] |= !knew(i) && a.2 == 2; // #371, #410
            bad[3] |= !knew(i) && a.1; // it bears a danger that it knew of (#361)
        }
        for (f, b) in fails.iter_mut().zip(bad) {
            *f += u32::from(b);
        }
        if bad == [false; 4] {
            left.push(rule);
        }
    }
    let one = left.first().copied().unwrap_or(0);
    // with each asked by itself left out, how many rules would be left
    let without: Vec<usize> = (0..4).map(|k| (0..1u32 << states.len()).filter(|rule| {
        let knew = |i: usize| rule >> i & 1 == 1;
        states.iter().enumerate().all(|(i, a)| {
            (k == 0 || !(knew(i) && !a.0 && a.2 == 0)) && (k == 1 || states.iter().enumerate().all(|(j, b)| (a.1, a.2 > 0) != (b.1, b.2 > 0) || knew(i) == knew(j))) && (k == 2 || knew(i) || a.2 != 2) && (k == 3 || knew(i) || !a.1)
        })
    }).count()).collect();
    // does it go, where neither can wait; and does it owe what its staying cost: whoever could have asked does (#290)
    let bears = |i: usize| (one >> i & 1 == 1, true);
    let mut better = [[0u32; 2]; 2]; // pairs asked, and how many differ
    for (i, a) in states.iter().enumerate() {
        for (j, b) in states.iter().enumerate() {
            cases += 1;
            if a.0 && b.0 && a.1 == b.1 && a.2 == 1 && b.2 == 2 {
                better[0][0] += 1;
                better[0][1] += u32::from(bears(i) != bears(j)); // to shut one's ears, against to listen
            }
            if a.0 && !a.1 && a.2 == 0 && !b.0 && b.2 == 0 {
                better[1][0] += 1;
                better[1][1] += u32::from(bears(i) != bears(j)); // to have looked away unseen, against to have been careless
            }
        }
    }
    counts(format!("{left:?} {fails:?} without {without:?} better {better:?}"), "[502] [256, 496, 448, 448] without [2, 8, 2, 2] better [[2, 0], [1, 0]]")?;
    Ok(cases)
}

/// Who owes for the host's death (#413)? The air wasn't enough for both. The one that used it was a guest whose leave still ran (0), one whose leave was over and that couldn't go (1), the same, and it had hidden that it would be stuck (2), one that could have gone and was careless (3), or knew it (4), a stowaway (5), one that a wave threw in (6), one made there (7);
/// beside them somebody that hit the host in defending itself against another (8). The host would have lived without it, or would have died as soon anyway. As the older results are worded they clash; and by the letter of #411 the stroke of the hour at which a leave ends makes one that did nothing owe for a death.
pub(super) fn whose_death() -> Check {
    let mut cases = 0u64;
    let mut found = vec![];
    for mended in [false, true] {
        let mut clashes = std::collections::BTreeMap::new();
        let [mut clashing, mut owe, mut letter] = [0u32; 3];
        for (who, anyway) in (0..9u8).flat_map(|w| [false, true].map(|a| (w, a))) {
            cases += 1;
            let mut says: Vec<(u32, bool)> = vec![];
            // something it did, or left undone though it could have done it, without leave
            let act = matches!(who, 2..=5 | 8);
            let without_leave = who != 0;
            if anyway {
                says.push((115, false)); // nothing is lost by it
            } else {
                if without_leave && (!mended || act) {
                    says.push((115, true)); // what is another's was used, meant or not: all that came of it
                }
                if !mended && !matches!(who, 4 | 5 | 8) || mended && !act {
                    says.push((157, false)); // by nobody's wrong: it lies where it falls
                }
                if who == 2 {
                    says.push((358, true));
                }
                if who == 3 {
                    says.push((290, true)); // it would have been told had it asked
                }
                if who == 8 {
                    says.push((174, true));
                }
                if who == 7 {
                    says.push((308, false)); // nobody has a part in being made
                }
            }
            let one = act && !anyway;
            clashing += u32::from(pull_apart(&says, &mut clashes));
            if mended && (says.is_empty() || says.iter().any(|s| s.1 != one)) {
                return fail("one rule on a death", (who, anyway, says));
            }
            owe += u32::from(one);
            letter += u32::from(!anyway && without_leave && !act);
        }
        found.push((clashes, clashing, owe, letter));
    }
    // the leave ends in some round, the air gives out in some round; it couldn't go. Does the verdict turn on which comes first, though it did the same in both? By the letter of #411
    let mut stroke = 0u32;
    for air_out in 1..6u32 {
        let owes = |ends: u32| ends < air_out; // the letter of #411: from then on it uses what is another's without leave
        for ends in 1..6u32 {
            cases += 1;
            stroke += u32::from(owes(ends) != owes(ends + 1));
        }
    }
    counts(format!("{found:?} {stroke}"), "[({(115, 157): 5, (115, 308): 1, (290, 157): 1, (358, 157): 1}, 5, 5, 3), ({}, 0, 5, 3)] 4")?;
    Ok(cases)
}

/// The table on guardians (#188, #190) beside the one on where a harm comes from (#289), for a drone (#414). What may be done while the danger is there: do they say the same?
/// And who owes afterwards? Every history of up to four events before the harm and two after it: its guardian leaves it, hands it over, or dies; somebody takes it in; its guardian sends it to do the harm.
/// #289 as worded asks whether the drone has a guardian; #188 and #180 ask who was guardian when it was done, who had left it so, and who sent it.
pub(super) fn wards_and_harms() -> Check {
    let mut cases = 0u64;
    let mut same = [0u32; 2];
    for (act, force) in [(0u32, 0u8), (2, 2), (3, 3)] {
        cases += 1;
        let of_harms = one_rule(&Facts { on: On::Drone, guards: false, why: Why::Danger, is: Is::Surely, doing: Doing::NoWrong, stake: 3, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: pick(force) });
        // only this act would do
        same[usize::from(of_harms != guarded(Clear::Surely, false, Clear::Not, 1 << act, act))] += 1;
    }
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Ev { Leaves, HandsOver, TakenIn, Dies, Sends }
    use Ev::*;
    const ALL: [Ev; 5] = [Leaves, HandsOver, TakenIn, Dies, Sends];
    #[derive(Clone, Default)]
    struct Ward { guardian: Option<u32>, left_by: Option<u32>, sent_by: Vec<u32>, next: u32 }
    fn step(w: &Ward, e: Ev) -> Option<Ward> {
        let mut n = w.clone();
        match (e, w.guardian) {
            (Leaves, Some(g)) => (n.guardian, n.left_by) = (None, Some(g)),
            (Dies, Some(_)) => n.guardian = None,
            (HandsOver, Some(_)) | (TakenIn, None) => (n.guardian, n.left_by, n.next) = (Some(w.next), None, w.next + 1),
            (Sends, Some(g)) if !w.sent_by.contains(&g) => n.sent_by.push(g),
            _ => return None,
        }
        Some(n)
    }
    let mut histories = vec![(vec![], Ward { guardian: Some(0), next: 1, ..Default::default() })];
    let mut from = 0;
    for _ in 0..4 {
        let to = histories.len();
        for i in from..to {
            for e in ALL {
                if let Some(w) = step(&histories[i].1, e) {
                    let mut h: Vec<Ev> = histories[i].0.clone();
                    h.push(e);
                    histories.push((h, w));
                }
            }
        }
        from = to;
    }
    // by what they part: it was left (0), it was sent (1), its guardian died after the harm (2), it has another guardian since (3)
    let mut parts = [0u32; 4];
    let (mut agree, mut nobody, mut wrong_one, mut let_off) = (0u32, 0u32, 0u32, 0u32);
    for (before, then) in &histories {
        // who owes, by the wards: walked step by step
        let mut owes: Vec<u32> = then.guardian.or(then.left_by).into_iter().chain(then.sent_by.iter().copied()).collect();
        owes.sort_unstable();
        owes.dedup();
        // the same off the whole history: the last thing that happened to its guardianship was a death, or it wasn't
        let last = before.iter().rev().find(|e| **e != Sends);
        if owes.is_empty() != (last == Some(&Dies) && then.sent_by.is_empty()) {
            return fail("who owes, off the whole history", (before, owes));
        }
        nobody += u32::from(owes.is_empty());
        let mut after = vec![then.clone()];
        for e in [Leaves, HandsOver, TakenIn, Dies] {
            if let Some(w) = step(then, e) {
                after.extend([Leaves, HandsOver, TakenIn, Dies].iter().filter_map(|x| step(&w, *x)));
                after.push(w);
            }
        }
        for now in after {
            cases += 1;
            let worded: Vec<u32> = now.guardian.filter(|_| harm_answered(Being::Drone, HeldBy::Kept)).into_iter().collect();
            if worded == owes {
                agree += 1;
                continue;
            }
            wrong_one += u32::from(worded.iter().any(|g| !owes.contains(g)));
            let_off += u32::from(owes.iter().any(|g| !worded.contains(g)));
            parts[0] += u32::from(then.guardian.is_none() && then.left_by.is_some());
            parts[1] += u32::from(then.sent_by.iter().any(|s| then.guardian != Some(*s)));
            parts[2] += u32::from(then.guardian.is_some() && now.guardian.is_none());
            parts[3] += u32::from(now.guardian.is_some() && now.guardian != then.guardian);
        }
    }
    counts(format!("{same:?} {} {nobody}, {} {agree} {wrong_one} {let_off} {parts:?}", histories.len(), cases - 3), "[3, 0] 95 10, 687 61 296 606 [105, 308, 212, 296]")?;
    Ok(cases)
}

/// Three tables say who owes: where a harm comes from (#289), neglect (#361), and who pays (#370). Where they speak of one case, do they say the same (#415)?
/// A robot that did it itself; a drone with a guardian or none; a thing whose keeper could tell and avert it, couldn't tell, or that nobody keeps; a patient left asleep; a deposit; one that stood by. Another's own wrong came in between or not; the harmed one knew nothing, knew and came, or let it grow; others would surely, perhaps or surely not have helped.
/// Where two part, by what: the harmed one knew and came; another's wrong came in between; nobody else would have helped; or more than one of these.
pub(super) fn who_owes_thrice() -> Check {
    let mut cases = 0u64;
    let mut asked = [0u32; 3];
    let mut parts = [[0u32; 4]; 3];
    // as neglect; as one that pays; as a source of harm: what it is, and who holds it
    let who: [(Option<Near>, Part, Knew, Option<(Being, HeldBy)>); 9] = [
        (None, Part::Hand, Knew::Saw, Some((Being::Robot, HeldBy::Nobody))),
        (None, Part::Guardian, Knew::Saw, Some((Being::Drone, HeldBy::Kept))),
        (Some(Near::By), Part::By, Knew::Saw, Some((Being::Drone, HeldBy::Nobody))),
        (Some(Near::Keeper), Part::Keeper, Knew::HadItAsked, Some((Being::Good, HeldBy::Neglected))),
        (Some(Near::Keeper), Part::Keeper, Knew::CouldntTell, Some((Being::Good, HeldBy::Kept))),
        (Some(Near::By), Part::By, Knew::Saw, Some((Being::Good, HeldBy::Nobody))),
        (Some(Near::Opened), Part::Left, Knew::HadItAsked, None),
        (Some(Near::Opened), Part::Left, Knew::CouldntTell, None),
        (Some(Near::Deposit), Part::Deposit, Knew::HadItAsked, None),
    ];
    for (near, part, sees, source) in who {
        for (other, victim, others) in (0..18u32).map(|c| (c % 2 == 1, Victim::ALL[(c / 2 % 3) as usize], c / 6)) {
            cases += 1;
            let pays = has_to_pay(part, sees, other, victim);
            let neglects = near.map(|n| neglect_answered(n, sees.into(), victim, others));
            let harms = source.map(|(kind, held_by)| harm_answered(kind, held_by));
            for (k, (a, b)) in [(Some(pays), neglects), (Some(pays), harms), (neglects, harms)].into_iter().enumerate() {
                let (Some(a), Some(b)) = (a, b) else { continue };
                asked[k] += 1;
                if a != b {
                    // the one thing that has to be otherwise for the two to agree; if none will do, it is unexplained
                    let with = |o: bool, v: Victim, h: u32| {
                        let all = [Some(has_to_pay(part, sees, o, v)), near.map(|n| neglect_answered(n, sees.into(), v, h)), harms];
                        all[[0, 0, 1][k]] == all[[1, 2, 2][k]]
                    };
                    parts[k][if with(other, Victim::NoPart, others) { 0 } else if with(false, victim, others) { 1 } else if with(other, victim, 0) { 2 } else { 3 }] += 1;
                }
            }
        }
    }
    counts(format!("{asked:?} {parts:?}"), "[126, 108, 72] [[0, 6, 6, 0], [3, 6, 0, 3], [6, 0, 0, 0]]")?;
    Ok(cases)
}

/// The table on two that want one thing (#249) with what has changed since (#416). In a third's room the first one has no title to the room, and what it brought is its own: it may hold the other off that as well as off its life. And to take a third's bread is a wrong (#237), which anybody may stop (#36), if only by a hold, as its owner might.
fn against_rival_since(r: &Rivals) -> bool {
    let nobodys_word = r.word == GivenTo::Nobody;
    against_rival(r)
        || (r.thing == Wanted::ThirdsRoom && nobodys_word && r.first == First::Itself && r.cost == 1 && one_rule(&Facts { on: On::Robot, guards: false, why: Why::Danger, is: pick(u8::from(!r.sure)), doing: Doing::OwnWrong, stake: 0, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: r.force }))
        || (r.thing == Wanted::ThirdsBread && nobodys_word && r.force == Force::Hold)
}

/// The same since #563: a third's room is open to nobody without leave, in use or not. So either may be held off it for its owner, as off a third's bread.
fn against_rival_now(r: &Rivals) -> bool {
    against_rival_since(r) || (r.thing == Wanted::ThirdsRoom && r.word == GivenTo::Nobody && r.force == Force::Hold)
}

/// Two that want one thing (#249), beside the table of things (#352). May the other have or use it? Then the first may not keep it off; and if not, somebody may, for what is no wrong nobody may stop, and what is one anybody may (#19, #36).
/// All cases of #249, by a hold: as worded and as mended. What is let go though nobody permits it, by the thing; what is both permitted and stopped. Then by how much more force the mended rule lets anybody use, and where each may hold the other.
pub(super) fn rivals_and_things() -> Check {
    let mut cases = 0u64;
    let mut gap = [[0u32; 5]; 2];
    let mut both_ways = [0u32; 2];
    let mut now = [0u32; 3]; // where the two part (open and held off, or neither), where more may be held off than before, and where somebody may be
    let (mut asked, mut more_force, mut each_other) = (0u32, 0u32, [0u32; 5]);
    for code in 0..5 * 3 * 3 * 3 * 2 * 4u32 {
        let (thing, first, word) = ((code % 5) as u8, (code / 5 % 3) as u8, (code / 15 % 3) as u8);
        let (cost, sure, force) = ([0, 1, 3][(code / 45 % 3) as usize], code / 135 % 2 == 0, (code / 270) as u8);
        if (word > 0 && thing != 2 && thing != 3) || force == 1 {
            continue;
        }
        cases += 1;
        let r = Rivals { thing: pick(thing), first: pick(first), word: pick(word), cost, sure, force: pick(force) };
        // the same seen by the other
        let back = Rivals { thing: pick([4, 1, 2, 3, 0][thing as usize]), first: pick([1, 0, 2][first as usize]), word: pick([0, 2, 1][word as usize]), ..r };
        if force > 0 {
            more_force += u32::from(against_rival_since(&r) != against_rival(&r));
            continue;
        }
        asked += 1;
        let t = |whose: u8, how: u8, act: u8, busy: bool| Thing { whose: pick(whose), how: pick(how), kind: pick(u8::from(thing != 1 && thing != 3)), act: pick(act), debt: Debt::Nothing, last: false, givers_last: false, want: cost == 3, spoils: false, busy };
        // it stops what was rightly begun before it (#113, #231)
        let stops = first == 0 && cost > 0;
        let others = match (thing, word) {
            (0, _) | (_, 1) => t(1, 1, 1, true),
            (4, _) | (_, 2) => t(2, 0, 1, false),
            (1, _) => if stops { t(1, 1, 1, true) } else { t(2, 0, 1, false) },
            (2, _) => t(3, if stops { 3 } else { 0 }, 0, stops),
            _ => t(3, 0, 1, false),
        };
        if !thing_fits(&others) {
            return fail("no such case of things", others);
        }
        // and as both are now (#563)
        now[0] += u32::from(may_have(&others) == against_rival_now(&r));
        now[1] += u32::from(against_rival_now(&r) && !against_rival_since(&r));
        now[2] += u32::from(against_rival_now(&r));
        let may = may_have_until_563(&others);
        for (k, held) in [against_rival(&r), against_rival_since(&r)].into_iter().enumerate() {
            gap[k][thing as usize] += u32::from(!may && !held);
            both_ways[k] += u32::from(may && held);
        }
        each_other[thing as usize] += u32::from(against_rival_since(&r) && against_rival_since(&back));
    }
    counts(format!("{asked} {gap:?} {both_ways:?} {more_force} {each_other:?} {now:?}"), "162 [[0, 0, 2, 18, 0], [0, 0, 0, 0, 0]] [0, 0] 0 [0, 0, 0, 18, 0] [0, 14, 94]")?;
    Ok(cases)
}

/// Who pays (#370) beside the table of things (#352), for a friend that has what a debtor gave away (#360, #417). It has a loaf, a place, or a part it speaks with; it is its last or not; it was its giver's last or not; its giver owes for a wrong, or for one by which the creditor is in want; the friend was told, would have been told had it asked, or couldn't tell.
/// Three things may be so: no claim goes along with the gift; the creditor may take it now; or the claim goes along and the hand waits. #370 has the friend owe whenever it could tell. For what?
/// And does the friend ever lose what the debtor itself would keep?
pub(super) fn friends_and_things() -> Check {
    let mut cases = 0u64;
    // of each: how many, and how often #370 has the friend owe
    let mut states = [[0u32; 2]; 3];
    let mut nobody_told = 0u32;
    let mut worse_than_debtor = [0u32; 3]; // by kind: taken from the friend, and its debtor would have kept its own
    for code in 0..3 * 2 * 2 * 2 * 2 * 3u32 {
        let (kind, last, givers_last) = ((code % 3) as u8, code / 3 % 2 == 1, code / 6 % 2 == 1);
        let (want, debt, sees) = (code / 12 % 2 == 1, 1 + (code / 24 % 2) as u8, code / 48);
        let t = Thing { whose: Whose::Holders, how: How::Gift, kind: pick(kind), act: Act::Have, debt: pick(debt), last, givers_last, want, spoils: false, busy: kind == 2 };
        if !thing_fits(&t) {
            continue;
        }
        cases += 1;
        // could the creditor have reached it while its debtor had it? (#345 (2))
        let along = !givers_last || debt == 2;
        let now = may_have(&t);
        if now && !along {
            return fail("taken, and no claim goes along", t);
        }
        worse_than_debtor[kind as usize] += u32::from(now && !may_have(&Thing { how: How::InOwnRight, givers_last: false, ..t }));
        // the hand waits only for somebody's only place or a voice
        if along && !now && !(kind == 2 || (kind == 1 && last)) {
            return fail("why does it wait", t);
        }
        let state = if !along { 0 } else if now { 1 } else { 2 };
        let owes = has_to_pay(Part::Friend, Knew::ALL[sees as usize], true, Victim::NoPart);
        states[state][0] += 1;
        states[state][1] += u32::from(owes);
        nobody_told += u32::from(state == 2 && !owes);
    }
    counts(format!("{states:?} {nobody_told} {worse_than_debtor:?}"), "[[36, 24], [42, 28], [30, 20]] 10 [6, 0, 0]")?;
    Ok(cases)
}

/// Who bears what permitted force took (#418)? 0 whoever it was done to, as it lost nothing that it would have had, or only by its own wrong; 1 whoever did it; 2 the drone's guardian.
fn bears_force(f: &Facts, has_guardian: bool) -> u8 {
    match (f.why, f.on) {
        _ if f.doing == Doing::OwnWrong => 0, // it was its own act that made the force needed (#119)
        (Why::AtOnesThing, _) | (Why::ForItsSake, _) => 0,   // put back where it would have been (#237, #286), or helped (#181)
        (_, On::Drone) if has_guardian => 2, // #188
        _ => 1,                 // stopped, and did no wrong (#185)
    }
}

/// Permitted force beside the table on who pays (#418): every case in which the table of conduct lets a robot or a drone be held, harmed or killed. By the letter of #370 whoever does something to another's body owes, always.
/// Of each case: did it lose anything that it would have had without what is being stopped? Who bears that? Then what the older sentences say of it, as they are worded: #119, #185 and #188.
pub(super) fn force_and_payment() -> Check {
    let mut cases = 0u64;
    let mut bears = [0u32; 3];
    let (mut charged, mut lost, mut clashing) = (0u32, [0u32; 2], 0u32);
    let mut clashes: std::collections::BTreeMap<(u32, u32), u32> = Default::default();
    for code in 0..2 * 2 * 3 * 4 * 3 * 3u32 {
        let (on, guards, why, is, doing, stake) = ((code % 2) as u8, code / 2 % 2 == 1, (code / 4 % 3) as u8, (code / 12 % 4) as u8, (code / 48 % 3) as u8, [0, 2, 3][(code / 144) as usize]);
        for rest in 0..4 * 2 * 3 * 2 * 2 * 2u32 {
            let (force, dies, worse) = ((rest % 4) as u8, rest / 4 % 2 == 1, (rest / 8 % 3) as u8);
            let (told_to_go, barred, has_guardian) = (rest / 24 % 2 == 1, rest / 48 % 2 == 1, rest / 96 == 1);
            let f = Facts { on: pick(on), guards, why: pick(why), is: pick(is), doing: pick(doing), stake, may_die: false, dies, worse: pick(worse), told_to_go, barred, milder: false, clear: true, force: pick(force) };
            // a hold by its own guardian is the guardian's say, and a robot has no guardian
            if guards || (has_guardian && on == 0) || !fits(&f) || !one_rule(&f) {
                continue;
            }
            cases += 1;
            let who = bears_force(&f, has_guardian);
            bears[who as usize] += 1;
            // the letter of #370: its own act, on what is another's
            charged += u32::from(has_to_pay(Part::Hand, Knew::Saw, false, Victim::NoPart) && who != 1);
            // at another's thing: is it ever left worse than without what brought it there? If that was no wrong of its own, and if it was
            lost[usize::from(doing == 0)] += u32::from(why == 1 && dies && worse > 0);
            // does whoever used the force owe?
            let mut says = vec![(119, false)];
            if doing != 0 && why == 0 {
                says.push((185, true));
                if on == 1 {
                    says.push((188, false));
                }
            }
            clashing += u32::from(pull_apart(&says, &mut clashes));
        }
    }
    counts(format!("{cases} {bears:?} {charged} {lost:?}, {clashing} {clashes:?}"), "219 [182, 27, 10] 192 [8, 32], 37 {(185, 119): 37, (185, 188): 20}")?;
    Ok(cases)
}

/// In another's hands (#419). A thing or a drone does harm while somebody else has it than whoever had it before: it was handed over for good, lent or left with it for a while, taken by a wrong, or taken out of the other's hands on a doubt, to be given back (#182, #190).
/// The first saw that it would do harm, would have been told had it asked, or couldn't tell; if it saw that, it said so or not. The same of the one that has it now. Who owes?
/// As worded (#289, #414) it is the one that keeps the thing now, if it neglected it, and of a drone its guardian. Counted: that nobody owes though one had seen it coming and kept silent; that one owes that couldn't tell, of a thing it had rightly; and where the mended rule differs.
pub(super) fn in_anothers_hands() -> Check {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Way { ForGood, Lent, Taken, OnDoubt }
    use Way::*;
    let mut cases = 0u64;
    let mut silent = [0u32; 2];
    let mut no_part = [[0u32; 2]; 2]; // for a thing; and for a drone, whose guardian owes whether or not it could tell
    let mut differ = [[0u32; 2]; 4];
    let mut owe = [0u32; 4]; // nobody, the first, the one that has it, both
    for (w, way) in [ForGood, Lent, Taken, OnDoubt].into_iter().enumerate() {
        for (drone, a, said, b) in (0..36u32).map(|c| (c % 2 == 1, c / 2 % 3, c / 6 % 2 == 1, c / 12)) {
            // one says only what one saw, and whoever was told knows
            if said && (a > 0 || b > 0) {
                continue;
            }
            cases += 1;
            // whose act put it into the other's hands: then it goes by what each could tell (#290), and whoever knew of the danger and took it on bears it (#182, #375)
            let first_gave = matches!(way, ForGood | Lent);
            // only what was handed over for good is the other's now (#356), a thing or the care of a drone
            let its_own_now = passes(way == ForGood, false, way != Taken, way != OnDoubt);
            let guardian_is_first = drone && !its_own_now;
            let first = if guardian_is_first {
                true // #188, whether or not it was careless
            } else if first_gave {
                a < 2 && b != 0
            } else {
                way == OnDoubt && a == 0 && b != 0 // its own thing, and a word would have been enough
            };
            let now = way == Taken || (drone && its_own_now) || b < 2;
            let mended = [first, now];
            let worded = if drone {
                [guardian_is_first, !guardian_is_first && harm_answered(Being::Drone, HeldBy::Kept)]
            } else {
                [false, harm_answered(Being::Good, if b < 2 { HeldBy::Neglected } else { HeldBy::Kept })]
            };
            for (k, r) in [worded, mended].into_iter().enumerate() {
                silent[k] += u32::from(!r[0] && !r[1] && a == 0 && !said && way != Taken);
                no_part[usize::from(drone)][k] += u32::from(r[0] && a == 2 || r[1] && b == 2 && way != Taken);
            }
            for (d, (x, y)) in differ[w].iter_mut().zip(worded.into_iter().zip(mended)) {
                *d += u32::from(x != y);
            }
            owe[usize::from(first) + 2 * usize::from(now)] += 1;
        }
    }
    counts(format!("{cases} silent {silent:?} no part {no_part:?} differ {differ:?} owe {owe:?}"), "80 silent [3, 0] no part [[0, 0], [12, 12]] differ [[8, 0], [4, 7], [0, 13], [2, 7]] owe [4, 11, 32, 33]")?;
    Ok(cases)
}

/// Robbed, and silent (#420). Somebody's dangerous thing was taken by a thief, and harms a third one. It had been kept so that it would have done harm where it was as well, or so that it was safe; it goes off by itself, or the thief does the harm with it; and whoever was robbed sees it coming, would have been told had it asked, or couldn't tell. Does it owe for that, having warned nobody?
/// All 4096 rules. Asked of each: a thief's wrong takes nothing off whoever was careless (R21), and puts nothing on whoever wasn't, so that this one owes no more than any other that saw it (#155); nobody owes for what it couldn't tell (#290), nor for what a thief chose to do (#370).
pub(super) fn robbed_and_silent() -> Check {
    let mut cases = 0u64;
    // safe where it was, by the thief's own choice, what it could tell
    let states: Vec<(bool, bool, u32)> = (0..12u32).map(|c| (c % 2 == 1, c / 2 % 2 == 1, c / 4)).collect();
    // what each condition says of a case, if it speaks of it
    let says = |k: usize, (safe, by_thief, sees): (bool, bool, u32)| -> Option<bool> {
        match k {
            0 => (!safe && !by_thief && sees < 2).then(|| neglect_answered(Near::Keeper, Could::TellAndAvert, Victim::NoPart, 0)), // as if it had never been stolen
            1 => safe.then(|| neglect_answered(Near::By, Could::TellAndAvert, Victim::NoPart, 0)), // its keeping brought nothing: a bystander
            2 => (sees == 2).then(|| neglect_answered(Near::Keeper, Could::NotTell, Victim::NoPart, 0)),
            _ => by_thief.then_some(false), // it didn't help it on
        }
    };
    let fits_all = |rule: u32, but: usize| (0..4).filter(|k| *k != but).all(|k| states.iter().enumerate().all(|(i, s)| says(k, *s).is_none_or(|v| v == (rule >> i & 1 == 1))));
    let mut left = vec![];
    let mut without = [0u32; 4];
    for rule in 0..1u32 << states.len() {
        cases += 1;
        if fits_all(rule, 4) {
            left.push(rule);
        }
        for (k, n) in without.iter_mut().enumerate() {
            *n += u32::from(fits_all(rule, k));
        }
    }
    // the rivals: never (#419), and whoever sees it owes a word. How often each parts from the four
    let rivals: [&dyn Fn((bool, bool, u32)) -> bool; 2] = [&|_| false, &|(_, _, sees)| sees == 0];
    let mut faults = [[0u32; 4]; 2];
    for (f, r) in faults.iter_mut().zip(rivals) {
        for (k, n) in f.iter_mut().enumerate() {
            *n += states.iter().filter(|s| says(k, **s).is_some_and(|v| v != r(**s))).count() as u32;
        }
    }
    counts(format!("{left:?} without {without:?} rivals {faults:?}"), "[17] without [4, 4, 2, 4] rivals [[2, 0, 0, 0], [1, 2, 0, 2]]")?;
    Ok(cases)
}

/// Through several hands (#421): deals (#356), things (#352) and who owes (#419, #420) on one thing that is a danger wherever it is. It goes through up to three hands: sold and paid for, sold on credit and never paid for, lent, stolen, or taken back by whoever it belongs to. Each saw the danger, would have been told had it asked, or couldn't tell; whoever passes it on says so or not. Then it harms a stranger.
/// #419 speaks of the last two hands only. Counted: that nobody owes, though somebody saw the danger and passed it on in silence; that somebody who would have owed is rid of it, though nobody took the danger on knowing of it; and that one owes that couldn't tell and stole nothing; and that one still owes though somebody took the thing on since and knew.
/// The same four for the rule that is left (whoever could tell, or stole it, until somebody takes it on rightly and knows of the danger), and for one that never lets go.
pub(super) fn through_several_hands() -> Check {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Way { Paid, Unpaid, Lent, Stolen, Back }
    use Way::*;
    /// One hand it was in: whose, how it came by it, and what it could tell when the thing left it
    #[derive(Clone, Copy, Debug)]
    struct Stay { who: usize, way: Option<Way>, sees: u32 }
    // who owes, off the whole chain
    fn owes(chain: &[Stay]) -> [bool; 4] {
        let (mut could, mut stole) = ([false; 4], [false; 4]);
        for s in chain {
            // whoever takes it on rightly and knows of the danger answers from then on
            if s.sees_on_taking() {
                could = [false; 4];
                stole = [false; 4];
            }
            // once it is back a thief has nothing more to do with it, but for what it could tell and didn't say
            if s.way == Some(Back) {
                stole = [false; 4];
            }
            could[s.who] |= s.sees < 2;
            stole[s.who] |= s.way == Some(Stolen);
        }
        [0, 1, 2, 3].map(|k| could[k] || stole[k])
    }
    impl Stay {
        fn sees_on_taking(&self) -> bool {
            self.sees == 0 && !matches!(self.way, None | Some(Stolen))
        }
    }
    let mut cases = 0u64;
    let mut faults = [[0u32; 4]; 3];
    let (mut longer, mut whose, mut stolen_on_credit) = (0u32, [0u32; 4], [0u32; 4]);
    for know in 0..81u32 {
        let first = [know % 3, know / 3 % 3, know / 9 % 3, know / 27];
        // the hands it was in, whose it is, how many have had it
        type State = (Vec<Stay>, [u32; 4], usize, usize);
        let next = |(chain, sees, owner, hands): &State| -> Vec<State> {
            let (sees, owner, hands, here) = (*sees, *owner, *hands, chain[chain.len() - 1]);
            let mut open = vec![];
                for (way, said) in [Paid, Unpaid, Lent, Stolen, Back].into_iter().flat_map(|w| [(w, false), (w, true)]) {
                    // one says what one saw, and not to a thief
                    if said && (here.sees > 0 || way == Stolen) || (way == Back && here.who == owner) {
                        continue;
                    }
                    let how = match here.way { Some(Stolen) => 2, Some(Paid) => 3, _ => 4 };
                    if way == Back {
                        assert!(may_have(&Thing { whose: Whose::Askers, how: pick(how), kind: Sort::Loaf, act: Act::Have, debt: Debt::Nothing, last: false, givers_last: false, want: false, spoils: false, busy: false }), "its owner may not have it back: {chain:?}");
                    }
                    let who = if way == Back { owner } else { hands };
                    let mut sees = sees;
                    if said {
                        sees[who] = 0;
                    }
                    let now = if passes(way == Paid, false, here.who == owner, true) { who } else { owner };
                    let mut c = chain.clone();
                    c.push(Stay { who, way: Some(way), sees: sees[who] });
                    open.push((c, sees, now, hands + usize::from(way != Back)));
                }
            open
        };
        courses(vec![(vec![Stay { who: 0, way: None, sees: first[0] }], first, 0, 1)], 3, next, |(chain, _, owner, hands)| {
            let (owner, hands, here) = (*owner, *hands, chain[chain.len() - 1]);
            // what one could tell that never had it doesn't matter: once is enough
            if chain.len() < 2 || first[hands..].iter().any(|k| *k > 0) {
                return Ok(());
            }
            cases += 1;
            longer += u32::from(chain.len() > 2);
            let before = chain[chain.len() - 2];
            // #419 and #420: the last two hands
            let mut worded = [false; 4];
            worded[here.who] |= here.sees < 2 || here.way == Some(Stolen);
            worded[before.who] |= before.sees < 2 && (here.way == Some(Stolen) || here.sees != 0);
            let mended = owes(chain);
            // had it a part, in its stay number i: it could tell, or had stolen it and the thing isn't back
            let part = |i: usize| chain[i].sees < 2 || (chain[i].way == Some(Stolen) && !chain[i + 1..].iter().any(|l| l.way == Some(Back)));
            for (f, r) in faults.iter_mut().zip([worded, mended, [0, 1, 2, 3].map(|w| chain.iter().any(|s| s.who == w))]) {
                f[0] += u32::from(!r.contains(&true) && chain.iter().any(|s| s.sees == 0));
                // by itself: would have owed had it stayed there, and nobody knew when taking it since
                f[1] += (0..chain.len()).filter(|i| {
                    part(*i) && !chain[i + 1..].iter().any(|l| l.sees_on_taking()) && !r[chain[*i].who]
                }).count() as u32;
                f[2] += (0..4).filter(|w| r[*w] && !(0..chain.len()).any(|i| chain[i].who == *w && part(i))).count() as u32;
                // it had a part, and somebody has taken it on since, knowing of the danger
                f[3] += (0..4).filter(|w| r[*w] && !(0..chain.len()).any(|i| chain[i].who == *w && part(i) && !chain[i + 1..].iter().any(|l| l.sees_on_taking())) && (0..chain.len()).any(|i| chain[i].who == *w && part(i))).count() as u32;
            }
            whose[usize::from(mended.contains(&true)) + 2 * usize::from(here.who == owner)] += 1;
            // sold on credit in silence by one that saw it, and stolen from a buyer that couldn't tell: who owes
            if chain.len() == 3 && chain[0].sees == 0 && chain[1].way == Some(Unpaid) && chain[1].sees == 2 && here.way == Some(Stolen) {
                for (n, o) in stolen_on_credit.iter_mut().zip(mended) {
                    *n += u32::from(o);
                }
            }
            Ok(())
        })?;
    }
    counts(format!("{cases} longer {longer} {faults:?} {whose:?} {stolen_on_credit:?}"), "14751 longer 14706 [[384, 5212, 0, 0], [0, 0, 0, 0], [0, 0, 9714, 23345]] [42, 13095, 24, 1590] [3, 0, 3, 0]")?;
    Ok(cases)
}

/// Robbed of a drone (#422). Who answers for what a drone does answers because it keeps it (#155, #188), or because it isn't kept any more by its own act. Walked step by step: its guardian sends it, leaves it, or lends it out; a thief takes it, and may send it; it comes back. Then it does harm, as it was sent to or by itself.
/// Who owes, by three readings: whoever is its guardian, always (#188, #419); whoever has it in hand; and whoever keeps it, or doesn't by an act of its own, with whoever sent it and every thief until it is back.
/// Counted: that one owes that has the drone no more, by nothing it did, and didn't send it; that its guardian gets rid of what it owes by an act of its own; that nobody owes.
pub(super) fn robbed_of_a_drone() -> Check {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Ev { Sends, Leaves, Lends, Stolen, ThiefSends, Back }
    use Ev::*;
    let mut cases = 0u64;
    let mut faults = [[0u32; 3]; 3];
    let (mut let_off, mut thief) = (0u32, 0u32);
    for len in 0..=4u32 {
        'next: for code in 0..6u32.pow(len) {
            let h: Vec<Ev> = (0..len).map(|i| [Sends, Leaves, Lends, Stolen, ThiefSends, Back][(code / 6u32.pow(i) % 6) as usize]).collect();
            // in whose hands it is: 0 its guardian's, 1 nobody's, 2 a borrower's, 3 a thief's; and by whose act it left its guardian's
            let (mut hand, mut own_act, mut sent, mut thief_sent) = (0u8, false, false, false);
            for e in &h {
                match (e, hand) {
                    (Sends, 0) if !sent => sent = true,
                    (Leaves, 0) => (hand, own_act) = (1, true),
                    (Lends, 0) => (hand, own_act) = (2, true),
                    (Stolen, 0..=2) => hand = 3,
                    (ThiefSends, 3) if !thief_sent => thief_sent = true,
                    (Back, 2 | 3) => (hand, own_act) = (0, false),
                    _ => continue 'next, // it can't be so
                }
            }
            // by itself, or as one of those that sent it wanted
            for by in 0..3u8 {
                if (by == 1 && !sent) || (by == 2 && !thief_sent) {
                    continue;
                }
                cases += 1;
                let ordered = by == 1;
                let keeps = hand == 0;
                // robbed of what it had lent or left: it wasn't in its hands by its own act before, and a thief takes nobody in (#188)
                let mended = ordered || keeps || (own_act && by != 2);
                let thief_owes = hand == 3 || by == 2;
                let guardian = has_to_pay(Part::Guardian, Knew::CouldntTell, false, Victim::NoPart); // #188: whether or not it could tell
                let readings = [guardian, keeps, mended];
                for (f, owes) in faults.iter_mut().zip(readings) {
                    f[0] += u32::from(owes && !keeps && !own_act && !ordered);
                    f[1] += u32::from(!owes && (ordered || (own_act && by != 2)));
                    f[2] += u32::from(!owes && !thief_owes);
                }
                let_off += u32::from(guardian && !mended);
                thief += u32::from(guardian && !mended && thief_owes);
            }
        }
    }
    counts(format!("{cases} {faults:?} let off {let_off}, of these a thief owes {thief}"), "119 [[20, 0, 0], [0, 54, 32], [0, 0, 0]] let off 26, of these a thief owes 26")?;
    Ok(cases)
}

/// A claim that waits, through several friends (#423). A debtor gave its friend a house, on which its creditor has a claim; the debtor has nothing left. While somebody has nowhere else to live the hand waits (#352). Up to five things happen: whoever lives there is told of the claim; it finds another place; it gives the house on, to somebody that has none. After each, the creditor waits another round.
/// Who owes for the round: #417 as worded, whoever has the house and was told; and with #421, also whoever was told and gave it on, until somebody takes it that was told; and, beside these, whoever has it, told or not. Counted: rounds for which nobody owes though somebody that was told made the creditor wait; somebody that wasn't told and owes; and how often the creditor might have had the house just before it was given on, and not after.
pub(super) fn waiting_through_hands() -> Check {
    let mut cases = 0u64;
    let mut faults = [[0u32; 2]; 3];
    let (mut again, mut after_told, mut rounds) = (0u32, 0u32, 0u32);
    // what the creditor may do: by the table of things
    let takes = |elsewhere: bool| may_have(&Thing { whose: Whose::Holders, how: How::Gift, kind: Sort::Place, act: Act::Have, debt: Debt::ForAWrong, last: !elsewhere, givers_last: false, want: false, spoils: false, busy: false });
    for len in 1..=5u32 {
        'next: for code in 0..4u32.pow(len) {
            let (mut told, mut elsewhere) = (false, false);
            // one before it was told, had found another place, and could have handed the house to the creditor instead of giving it on
            let mut giver = false;
            let (mut wait, mut nobody, mut untold, mut anew, mut knowing) = (0u32, [0u32; 3], [0u32; 3], 0u32, 0u32);
            for i in 0..len {
                match code / 4u32.pow(i) % 4 {
                    0 if !told => told = true,
                    1 if !elsewhere => elsewhere = true,
                    // given on in silence (2), or the next is told (3); it says only what it was told itself
                    e @ (2 | 3) if elsewhere && (e == 2 || told) => {
                        anew += u32::from(takes(true) && !takes(false));
                        knowing += u32::from(told);
                        giver = e == 2 && (told || giver);
                        told = e == 3;
                        elsewhere = false;
                    }
                    _ => continue 'next,
                }
                // it is taken as soon as that may be, unless whoever has it is about to give it on: so each round here is one of waiting
                wait += 1;
                let has_it = has_to_pay(Part::Friend, if told { Knew::Saw } else { Knew::CouldntTell }, true, Victim::NoPart);
                for (k, owes) in [has_it, has_it || giver, true].into_iter().enumerate() {
                    nobody[k] += u32::from(!owes && giver);
                    untold[k] += u32::from(owes && !told && !giver);
                }
            }
            cases += 1;
            rounds += wait;
            again += anew;
            after_told += knowing;
            for k in 0..3 {
                faults[k][0] += nobody[k];
                faults[k][1] += untold[k];
            }
        }
    }
    counts(format!("{cases} rounds {rounds} {faults:?} anew {again}, of these after it was told {after_told}"), "36 rounds 142 [[24, 0], [0, 0], [0, 47]] anew 45, of these after it was told 28")?;
    Ok(cases)
}

/// Two dangers in one thing (#424). It goes through three hands, rightly each time. One danger was there from the start; the other comes in with the first, the second or the third hand, that altered it. The harm comes of the one, of the other, or only of both together. Of each danger each hand couldn't tell, would have been told had it asked, or saw it.
/// #421 frees whoever owes once somebody takes the thing on and knows of the danger. Of which? Read of any (0), or of what did the harm (1).
/// Counted: that one is let off that could tell of what did the harm and had brought it or passed it on, with nobody taking it on since that knew of that; and that one owes that couldn't tell of it, or had handed the thing on before it was there.
pub(super) fn two_dangers() -> Check {
    let mut cases = 0u64;
    let mut faults = [[0u32; 2]; 2];
    let mut owe = [0u32; 4];
    for (second, harm, code) in (0..3 * 3 * 729u32).map(|c| ((c % 3) as usize, c / 3 % 3, c / 9)) {
        cases += 1;
        // 0 couldn't tell, 1 would have been told had it asked, 2 saw it
        let sees = |hand: usize, danger: u32| code / 3u32.pow(2 * hand as u32 + danger) % 3;
        let of_harm = |hand: usize| match harm {
            2 => sees(hand, 0).min(sees(hand, 1)),
            d => sees(hand, d),
        };
        // had it a part: the first danger is there from the start; of the other it has one from when it came in
        let part = |hand: usize| harm != 1 || hand >= second;
        let any = |hand: usize| sees(hand, 0).max(if hand >= second { sees(hand, 1) } else { 0 });
        let mut out = [[false; 3]; 2];
        for (k, o) in out.iter_mut().enumerate() {
            for hand in 0..3 {
                let could = if k == 0 { any(hand) } else { of_harm(hand) };
                if hand > 0 && could == 2 {
                    *o = [false; 3];
                }
                o[hand] = part(hand) && could > 0;
            }
        }
        for (k, o) in out.iter().enumerate() {
            for hand in 0..3 {
                let freed = (hand + 1..3).any(|l| of_harm(l) == 2);
                faults[k][0] += u32::from(part(hand) && of_harm(hand) > 0 && !freed && !o[hand]);
                faults[k][1] += u32::from(o[hand] && (of_harm(hand) == 0 || !part(hand)));
            }
        }
        owe[out[1].iter().filter(|o| **o).count()] += 1;
    }
    counts(format!("{cases} {faults:?} owe {owe:?}"), "6561 [[1948, 2800], [0, 0]] owe [807, 3828, 1602, 324]")?;
    Ok(cases)
}

/// Turns (#425): "you have had it, and I haven't yet." Four rules for one thing that lasts: whoever has it goes on till it lets go (title); till it is done, and then whoever has waited longest; turns, and whoever has had it least goes next; turns, and whoever has waited longest goes next.
/// (1) Every history of up to seven steps by two robots. The state is who is using the thing now. In how many states does a rule give one verdict after one history and another after another?
/// (2) A newcomer comes every so many rounds. Each needs the thing for some rounds, in pieces or in one go. Does one that came early and began never get done, in 1500 rounds? Does one never begin?
/// (3) Two robots and two things, each had for some rounds. How often does it change who goes first whether one counts by the thing or both as one?
pub(super) fn you_had_your_turn() -> Check {
    let mut cases = 0u64;
    // (1)
    let mut seen = [[0u8; 3]; 4]; // by rule and state: verdicts met: 1 the first may have it, 2 the other, 4 whoever takes it
    for len in 0..=7u32 {
        'next: for code in 0..4u32.pow(len) {
            let (mut now, mut had, mut last) = (None::<usize>, [0u32; 2], [0u32; 2]);
            for i in 0..len {
                match (code / 4u32.pow(i) % 4, now) {
                    (r @ (0 | 1), None) => now = Some(r as usize),
                    (2, Some(_)) => now = None,
                    (3, _) => {}
                    _ => continue 'next,
                }
                if let Some(r) = now {
                    (had[r], last[r]) = (had[r] + 1, i + 1);
                }
            }
            cases += 1;
            let goes = |a: u32, b: u32| match a.cmp(&b) { std::cmp::Ordering::Less => 1, std::cmp::Ordering::Greater => 2, _ => 4u8 };
            let holds = now.map_or(4, |r| 1 << r);
            for (rule, v) in [holds, now.map_or(goes(last[0], last[1]), |r| 1 << r), goes(had[0], had[1]), goes(last[0], last[1])].into_iter().enumerate() {
                seen[rule][now.map_or(2, |r| r)] |= v;
            }
        }
    }
    let two = seen.map(|s| s.iter().filter(|v| v.count_ones() > 1).count());
    // (2)
    let mut never = [[0u32; 2]; 4];
    let mut worlds = [0u32; 4];
    for (rule, turn, every, need, one_go) in (0..4 * 3 * 4 * 5 * 2usize).map(|c| (c % 4, 1 + (c / 4 % 3) as u32, 1 + (c / 12 % 4) as u32, 1 + (c / 48 % 5) as u32, c / 240 == 1)) {
        if rule < 2 && turn > 1 {
            continue; // no turns there
        }
        cases += 1;
        worlds[rule] += 1;
        #[derive(Clone, Copy, Default)]
        struct Robot { had: u32, run: u32, last: u32, done: bool }
        let mut all: Vec<Robot> = Vec::new();
        let mut now: Option<usize> = None;
        for t in 0..1500u32 {
            if t % every == 0 {
                all.push(Robot { last: t, ..Default::default() });
            }
            let wants = |r: &Robot| rule == 0 || !r.done;
            let open = || (0..all.len()).filter(|i| wants(&all[*i]));
            let next = now.filter(|i| wants(&all[*i]) && (rule < 2 || all[*i].run % turn != 0)).or_else(|| if rule == 2 { open().min_by_key(|i| (all[*i].had, all[*i].last)) } else { open().min_by_key(|i| all[*i].last) });
            if now != next {
                if let Some(i) = now {
                    (all[i].last, all[i].run) = (t, 0);
                }
            }
            if let Some(i) = next {
                let r = &mut all[i];
                (r.had, r.run, r.last) = (r.had + 1, r.run + 1, t + 1);
                r.done |= if one_go { r.run >= need } else { r.had >= need };
            }
            now = next;
        }
        let early = &all[..5];
        never[rule][0] += u32::from(early.iter().any(|r| r.had > 0 && !r.done));
        never[rule][1] += u32::from(early.iter().any(|r| r.had == 0));
    }
    // (3)
    let mut other = 0u32;
    for had in (0..256u32).map(|c| [c % 4, c / 4 % 4, c / 16 % 4, c / 64]) {
        cases += 1;
        let [first_x, first_y, second_x, second_y] = had;
        other += u32::from(first_x.cmp(&second_x) != (first_x + first_y).cmp(&(second_x + second_y)));
    }
    counts(format!("{two:?} {worlds:?} {never:?} by thing or both {other}"), "[0, 1, 3, 1] [40, 40, 120, 120] [[0, 40], [0, 0], [50, 0], [26, 0]] by thing or both 98")?;
    Ok(cases)
}

/// Did the owners together shut it out (#426)? Four places that nobody has. Somebody goes about some of them, to gather, and has taken none. Up to four takers come, each its own place, the lowest free first or the highest. Last comes one that finds a place, or none, and dies of that.
/// Who answers by #297, "an act has a part in a harm if, with some of the others there, it is this act that brings it"? What a harm is, by three readings: whatever leaves somebody worse off than without those acts; the loss of what was one's own; and, as #300 has it, the stop of a use that one already had.
/// Counted: takings that owe though they stopped nothing that anybody was doing; worlds in which the very first taking owes, by those that came after it; and takings that end somebody's use, for which nobody owes.
pub(super) fn together_the_owners() -> Check {
    let mut cases = 0u64;
    let mut faults = [[0u32; 3]; 3];
    let (mut shut_out, mut takings, mut last_too) = (0u32, 0u32, 0u32);
    for (goes_about, takers, from_top) in (0..16 * 5 * 2u32).map(|c| (c % 16, c / 16 % 5, c / 80 == 1)) {
        cases += 1;
        let place = |i: u32| 1u32 << if from_top { 3 - i } else { i };
        let taken = |acts: u32| (0..takers).filter(|i| acts >> i & 1 == 1).fold(0, |m, i| m | place(i));
        let nowhere = |acts: u32| taken(acts) == 15;
        shut_out += u32::from(nowhere((1 << takers) - 1));
        for act in 0..takers {
            takings += 1;
            // with some of the others there, is it this one that brings it?
            let with_some = |harm: &dyn Fn(u32) -> bool| (0..1u32 << takers).any(|s| s >> act & 1 == 0 && !harm(s) && harm(s | 1 << act));
            let comes = nowhere((1 << takers) - 1);
            let ends_use = goes_about & place(act) != 0;
            let owes = [comes && with_some(&nowhere) || ends_use, false, with_some(&|s| taken(s) & goes_about & place(act) != 0)];
            for (k, owes) in owes.into_iter().enumerate() {
                faults[k][0] += u32::from(owes && !ends_use);
                faults[k][1] += u32::from(owes && !ends_use && act == 0);
                faults[k][2] += u32::from(!owes && ends_use);
            }
            // whoever got the last place owes too: had the one shut out come a little sooner, it would have owed the next one
            last_too += u32::from(act == 3 && owes[0] && !ends_use);
        }
    }
    counts(format!("takings {takings}, shut out {shut_out} {faults:?} whoever got the last place {last_too}"), "takings 320, shut out 32 [[64, 16, 0], [0, 0, 160], [0, 0, 0]] whoever got the last place 16")?;
    Ok(cases)
}

/// Taken out on a doubt (#427). Somebody lawfully takes a drone, or a thing, out of another's hands, as it may be a danger, and is to give it back (#182, #190). Then it does harm. The doubt was made by a wrong of the one that had it, or by nobody's. That one saw what would happen, would have been told had it asked, or couldn't tell; and said so or didn't. So with whoever took it.
/// Does the first one owe? A drone's guardian in any case (#419 (3)); nobody that hasn't got it; or whoever has a part by an act of its own: it made the doubt by a wrong, or saw it and kept silent before one that didn't know.
/// Counted: that it owes with no act of its own in it; that it had one and is let off; that it goes otherwise for a drone than for a thing.
pub(super) fn taken_on_a_doubt() -> Check {
    let mut cases = 0u64;
    let mut faults = [[0u32; 3]; 3];
    let mut nobody = [[0u32; 2]; 3]; // by reading; and of these, somebody saw it
    for (made_it, a, said, b) in (0..36u32).map(|c| (c % 2 == 1, c / 2 % 3, c / 6 % 2 == 1, c / 12)) {
        // one says only what one saw, and whoever was told knows
        if said && (a > 0 || b > 0) {
            continue;
        }
        let silent = a == 0 && b != 0;
        let own_act = made_it || silent;
        let mut both = [[false; 2]; 3];
        for (d, drone) in [true, false].into_iter().enumerate() {
            cases += 1;
            let readings = [if drone { has_to_pay(Part::Guardian, Knew::ALL[a as usize], false, Victim::NoPart) } else { own_act }, false, made_it || (a == 0 && !said && b != 0)];
            for (k, owes) in readings.into_iter().enumerate() {
                both[k][d] = owes;
                faults[k][0] += u32::from(owes && !own_act);
                faults[k][1] += u32::from(!owes && own_act);
            }
            // whoever took it owes if it could tell and avert the harm (#419)
            let taker = has_to_pay(Part::Keeper, Knew::ALL[b as usize], false, Victim::NoPart);
            for (n, owes) in nobody.iter_mut().zip(readings) {
                n[0] += u32::from(!owes && !taker);
                n[1] += u32::from(!owes && !taker && a == 0);
            }
        }
        for (f, r) in faults.iter_mut().zip(both) {
            f[2] += u32::from(r[0] != r[1]);
        }
    }
    counts(format!("{cases} {faults:?} nobody, and somebody saw it {nobody:?}"), "40 [[8, 0, 8], [0, 24, 0], [0, 0, 0]] nobody, and somebody saw it [[2, 0], [12, 4], [4, 0]]")?;
    Ok(cases)
}

/// A helpless one that goes through several hands (#428), a drone or somebody asleep: it needs something, and comes to harm for want of it. Chains of up to three hands, as in #421: taken on for good, or for a while, taken by a wrong, brought back, or left. Each saw the need, would have been told had it asked, or couldn't tell; whoever hands it on says so, or doesn't.
/// Who answers? The table on neglect asks whoever has it now (#361). Beside it #421's rule for dangers, with needs in the place of dangers; and whoever ever had it.
/// Counted: that nobody answers though somebody saw the need and did nothing; that one is let off that could tell, with nobody since that took it on and knew; and that one answers that couldn't tell and did no wrong.
pub(super) fn helpless_through_hands() -> Check {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Way { TakenOn, ForAWhile, Stolen, Back, Left }
    use Way::*;
    let mut cases = 0u64;
    let mut faults = [[0u32; 3]; 3];
    let mut left_so = [0u32; 3];
    // each hand: who, how it came there, what it could tell, whether it has it (nobody has one that was left)
    type Hand = (usize, Option<Way>, u32);
    for know in 0..27u32 {
        let first = [know % 3, know / 3 % 3, know / 9];
        type State = (Vec<Hand>, [u32; 3], usize, usize);
        let next = |(chain, sees, whose, hands): &State| -> Vec<State> {
            let (sees, whose, hands, (here, how, _)) = (*sees, *whose, *hands, chain[chain.len() - 1]);
            let left = how == Some(Left);
            let mut open = vec![];
                for (way, said) in [TakenOn, ForAWhile, Stolen, Back, Left].into_iter().flat_map(|w| [(w, false), (w, true)]) {
                    // one says what one saw, to somebody that takes it on; one that was left has nobody to say it, and is found
                    if said && (sees[here] > 0 || left || matches!(way, Stolen | Left)) || (way == Back && here == whose && !left) || (way == Left && left) {
                        continue;
                    }
                    let who = match way { Back => whose, Left => here, _ => hands };
                    if who > 2 {
                        continue;
                    }
                    let mut sees = sees;
                    if said {
                        sees[who] = 0;
                    }
                    let mut c = chain.clone();
                    c.push((who, Some(way), sees[who]));
                    let now = if way == TakenOn && here == whose { who } else { whose };
                    open.push((c, sees, now, hands.max(who + 1)));
                }
            open
        };
        courses(vec![(vec![(0, None, first[0])], first, 0, 1)], 3, next, |(chain, _, _, hands)| {
            let (here, how, _) = chain[chain.len() - 1];
            let left = how == Some(Left);
            if first[*hands..].iter().any(|k| *k > 0) {
                return Ok(());
            }
            cases += 1;
            let knows = |h: &Hand| h.2 == 0 && matches!(h.1, Some(TakenOn | ForAWhile | Back));
            let wrong = |i: usize| chain[i].1 == Some(Stolen) && !chain[i + 1..].iter().any(|h| h.1 == Some(Back));
            let part = |i: usize| chain[i].2 < 2 || wrong(i);
            let freed = |i: usize| chain[i + 1..].iter().any(&knows);
            // the table on neglect: whoever has it, if it could tell; one that was left is with nobody
            let mut worded = [false; 3];
            worded[here] = !left && (neglect_answered(Near::Guardian, Knew::ALL[chain[chain.len() - 1].2 as usize].into(), Victim::NoPart, 0) || how == Some(Stolen));
            // #421, walked from hand to hand
            let mut mended = [false; 3];
            let mut thief = [false; 3];
            for h in chain {
                if knows(h) {
                    (mended, thief) = ([false; 3], [false; 3]);
                }
                if h.1 == Some(Back) {
                    thief = [false; 3];
                }
                mended[h.0] |= h.2 < 2;
                thief[h.0] |= h.1 == Some(Stolen);
            }
            let mended = [0, 1, 2].map(|w| mended[w] || thief[w]);
            let ever = [0, 1, 2].map(|w| chain.iter().any(|h| h.0 == w));
            for (k, (f, r)) in faults.iter_mut().zip([worded, mended, ever]).enumerate() {
                let nobody = !r.contains(&true) && chain.iter().any(|h| h.2 == 0);
                f[0] += u32::from(nobody);
                left_so[k] += u32::from(nobody && left);
                f[1] += u32::from((0..chain.len()).any(|i| part(i) && !freed(i) && !r[chain[i].0]));
                f[2] += u32::from((0..3).any(|w| r[w] && !(0..chain.len()).any(|i| chain[i].0 == w && part(i) && !freed(i))));
            }
            Ok(())
        })?;
    }
    counts(format!("{cases} {faults:?}, of the first where it was left {left_so:?}"), "2520 [[598, 1498, 0], [0, 0, 0], [0, 0, 2202]], of the first where it was left [375, 0, 0]")?;
    Ok(cases)
}

/// What it is to have been told (#429). Harm comes of a thing. There are five things that would have averted it, from a small care to not taking the thing at all. The seller saw, or would have been told had it asked, that some of them would, and said some of that. The buyer could tell some by itself.
/// When is the seller free? If it said any word at all; if it said just what would come, all there is to know; or if nothing that it kept back would have let the buyer avert the harm at less cost than what the buyer knew then.
/// Counted: that it is free, and a word it could have said would have spared the buyer something; that it owes though it had nothing more to say that would.
pub(super) fn been_told() -> Check {
    let mut cases = 0u64;
    let mut faults = [[0u32; 2]; 3];
    let (mut wide, mut free) = ([0u32; 2], [0u32; 3]);
    // what would avert it: the least costly that somebody knows of, 5 for nothing; the last, 4, is not to take it at all
    let least = |k: u32| (0..5).find(|m| k >> m & 1 == 1).unwrap_or(5);
    for (would, could, said, by_itself) in (0..1u32 << 20).map(|c| (c & 31, c >> 5 & 31, c >> 10 & 31, c >> 15)) {
        // not to take it averts every harm by it; one can tell only what is so, and says only what one can tell
        if would & 16 == 0 || could & !would != 0 || said & !could != 0 || by_itself & !would != 0 {
            continue;
        }
        cases += 1;
        let knew = said | by_itself;
        let more = least(could | knew) < least(knew);
        for (k, freed) in [said != 0, said == would, !more].into_iter().enumerate() {
            free[k] += u32::from(freed);
            faults[k][0] += u32::from(freed && more);
            faults[k][1] += u32::from(!freed && !more);
            // "use at your own risk": it said only that harm may come, and that whoever takes it takes that on
            if k == 2 && said == 16 && by_itself & !16 == 0 {
                wide[usize::from(freed)] += 1;
            }
        }
    }
    counts(format!("{cases} free {free:?} {faults:?} own risk {wide:?}"), "14406 free [11906, 162, 11528] [[2050, 1672], [0, 11366], [0, 0]] own risk [130, 32]")?;
    Ok(cases)
}

/// Does whoever had it before owe for the harm it does? For everything by which one may have come to be without it, in one place, so that none can be left out (#430). A drone or a thing; what
/// that one could tell; whether the one that has it now took it on so that it frees the first (#566); and whether this harm would have come `anyway`, had it stayed where it was.
fn first_answers(drone: bool, gone: Gone, knew: Knew, next: impl Into<Next>, anyway: bool) -> bool {
    let next_frees = next.into().frees();
    match gone {
        Gone::HasIt | Gone::LeftIt => drone || knew.could_tell(),
        Gone::Died => false,
        Gone::LentIt => drone || (knew.could_tell() && !next_frees),
        Gone::HandedOver => knew.could_tell() && !next_frees,
        // a wrong changes nobody's standing but its doer's: as if it had never been robbed, but for what it answers for without a fault (#422)
        Gone::Robbed => knew.could_tell() && anyway,
        Gone::TakenOnADoubt => knew == Knew::Saw && !next_frees,
    }
}

/// Whoever had it before (#430). The sentences of #188, #290, #414, #419, #420, #422 and #427 on who owes once a drone or a thing has left its hands, each as its text has it, on every way in which it may have: which two part?
/// Those on robbery part over a drone that would have done the harm at home as well, and whose guardian saw that coming.
pub(super) fn whoever_had_it() -> Check {
    let mut clashes: std::collections::BTreeMap<(u32, u32), u32> = Default::default();
    let (mut cases, mut clashing, mut silent) = (0u64, 0u32, 0u32);
    let mut unlike = [0u32; 7]; // a drone and a thing part, by way
    let mut left = [0u32; 4]; // of #419 as amended, #420 and #422: which one the one rule keeps to, where they part
    for (g, gone) in Gone::ALL.into_iter().enumerate() {
        for (knew, next_knew, anyway) in (0..12usize).map(|c| (Knew::ALL[c % 3], c / 3 % 2 == 1, c / 6 == 1)) {
            for drone in [true, false] {
                cases += 1;
                let told_or = knew.could_tell() && !next_knew;
                let mut says: Vec<(u32, bool)> = Vec::new();
                match gone {
                    Gone::HasIt => says.push(if drone { (188, true) } else { (290, knew.could_tell()) }),
                    Gone::Died => says.push((414, false)),
                    Gone::LeftIt => says.push(if drone { (414, true) } else { (155, knew.could_tell()) }),
                    Gone::HandedOver => says.push((419, told_or)),
                    Gone::LentIt => says.push((419, drone || told_or)),
                    Gone::Robbed => {
                        if drone {
                            says.extend([(419, true), (422, false)]);
                        }
                        says.push((420, knew.could_tell() && anyway));
                    }
                    Gone::TakenOnADoubt => {
                        says.push((419, drone || (knew == Knew::Saw && !next_knew)));
                        if drone {
                            says.push((427, knew == Knew::Saw && !next_knew));
                        }
                    }
                }
                silent += u32::from(says.is_empty());
                clashing += u32::from(pull_apart(&says, &mut clashes));
                let one = first_answers(drone, gone, knew, next_knew, anyway);
                if !says.iter().any(|s| s.1 == one) {
                    return fail("no result says so", (drone, gone, knew, next_knew, anyway));
                }
                if drone && gone == Gone::Robbed {
                    for (l, s) in left.iter_mut().zip(&says) {
                        *l += u32::from(s.1 == one);
                    }
                    left[3] += u32::from(one);
                }
                unlike[g] += u32::from(drone && one != first_answers(false, gone, knew, next_knew, anyway));
            }
        }
    }
    counts(format!("{cases} silent {silent} clashing {clashing} {clashes:?} robbed of a drone: #419, #422, #420 kept to {left:?} a drone unlike a thing {unlike:?}"), "168 silent 0 clashing 22 {(419, 420): 8, (419, 422): 12, (419, 427): 10, (420, 422): 4} robbed of a drone: #419, #422, #420 kept to [4, 8, 12, 4] a drone unlike a thing [4, 0, 4, 0, 8, 0, 0]")?;
    Ok(cases)
}

/// To know of a danger, and to have agreed to it (#431). Somebody comes to harm by a danger that its keeper could tell of. It was on its own ground, on the keeper's, or on nobody's; its use there was there first, or the danger was; it knew of the danger or not, and it had agreed to it by word or not.
/// Who bears the loss? By the tables on neglect and on who pays, whoever knew (#361, #370); only whoever agreed (*sciens non est volens*); or whoever agreed, or came to it knowing, when the danger was there first (#182).
/// Counted: that a mere word of warning lays the loss on somebody that goes on as before, where its use was first; and that whoever came later, and knew, lays on the keeper what it chose itself.
pub(super) fn knew_or_agreed() -> Check {
    let mut cases = 0u64;
    let mut faults = [[0u32; 2]; 3];
    let mut bears_it = [0u32; 3];
    for (own, danger_first, agreed) in (0..12u32).map(|c| (c % 3, c / 3 % 2 == 1, c / 6 == 1)) {
        // on its own ground nobody's danger is there first
        if own == 0 && danger_first {
            continue;
        }
        let victim = |knew: bool| match (knew, agreed, danger_first) {
            (false, _, _) => Victim::NoPart,
            (true, false, false) => Victim::WentOnKnowing,
            (true, _, _) => Victim::KnewAndCame,
        };
        let readings = |knew: bool| [knew, agreed && knew, !has_to_pay(Part::Keeper, Knew::Saw, false, victim(knew))];
        for knew in [false, true] {
            // nobody agrees to what it doesn't know of
            if agreed && !knew {
                continue;
            }
            cases += 1;
            for (k, bears) in readings(knew).into_iter().enumerate() {
                bears_it[k] += u32::from(bears);
                faults[k][0] += u32::from(bears && !readings(false)[k] && !agreed && !danger_first);
                faults[k][1] += u32::from(!bears && knew && danger_first);
            }
            // the table on neglect says the same
            if neglect_answered(Near::Keeper, Could::TellAndAvert, victim(knew), 0) == readings(knew)[2] {
                return fail("the two tables part", (own, danger_first, agreed, knew));
            }
        }
    }
    counts(format!("{cases} bears it {bears_it:?} {faults:?}"), "15 bears it [10, 5, 7] [[3, 0], [0, 2], [0, 0]]")?;
    Ok(cases)
}

/// A guardian that was only careless (#432). It did what may cost its drone something for good. It saw that, would have been told had it asked, or couldn't tell; and once told it would heed that, or go on.
/// May others keep the drone for good, or only take it out and give it back (#190)? Where a breach is sure, for good (#190 as worded); for good only where it saw it; or where it saw it, or was told and went on.
/// Counted: that it is kept for good though a word would have ended it (#171: nothing milder may do); that it goes back to one that was told and goes on; and that it is kept from one that couldn't have known.
pub(super) fn careless_guardian() -> Check {
    let mut cases = 0u64;
    let mut faults = [[0u32; 3]; 3];
    let mut for_good = [0u32; 3];
    for (knew, heeds, told) in Knew::ALL.into_iter().flat_map(|k| [(k, false, false), (k, true, false), (k, false, true), (k, true, true)]) {
        // whoever saw it needn't be told, and did it all the same
        if knew == Knew::Saw && (told || heeds) {
            continue;
        }
        cases += 1;
        let went_on = told && !heeds;
        let readings = [knew.could_tell() || went_on, knew == Knew::Saw, knew == Knew::Saw || went_on];
        for (k, keep) in readings.into_iter().enumerate() {
            for_good[k] += u32::from(keep);
            faults[k][0] += u32::from(keep && heeds);
            faults[k][1] += u32::from(!keep && told && !heeds);
            faults[k][2] += u32::from(keep && knew != Knew::Saw && !told);
        }
        // what is sure is a breach either way, and then the table lets it be taken for good
        if knew.could_tell() && !guarded(Clear::Not, false, Clear::Surely, 0, 5) {
            return fail("the table on guardians", (knew, heeds, told));
        }
    }
    counts(format!("{cases} for good {for_good:?} {faults:?}"), "9 for good [6, 1, 3] [[2, 0, 2], [0, 2, 0], [0, 0, 0]]")?;
    Ok(cases)
}

/// What perhaps wasn't let go of (#433). A thing was handed over. Its giver meant it to pass or not; what it let the other see was that it passes, that it doesn't, or something unclear.
/// May the other keep it? If it was meant so; unless it was clear that it doesn't pass; or only if it was clear that it does.
/// Counted: that two that look alike to everybody go two ways (R25); that a thing is lost to its owner, which neither meant nor showed that; and that one doesn't keep what it was clearly given.
pub(super) fn perhaps_let_go() -> Check {
    let mut cases = 0u64;
    let mut faults = [[0u32; 3]; 3];
    let mut goes_back = [0u32; 3]; // though it was meant to pass
    for shown in [Clear::Surely, Clear::Perhaps, Clear::Not] {
        let readings = |meant: bool| [meant, shown != Clear::Not, shown == Clear::Surely];
        for meant in [true, false] {
            cases += 1;
            for (k, let_go) in readings(meant).into_iter().enumerate() {
                let keeps = passes(let_go, false, true, true);
                faults[k][0] += u32::from(readings(true)[k] != readings(false)[k]);
                faults[k][1] += u32::from(keeps && !meant && shown != Clear::Surely);
                faults[k][2] += u32::from(!keeps && shown == Clear::Surely);
                goes_back[k] += u32::from(!keeps && meant);
            }
        }
    }
    counts(format!("{cases} {faults:?} meant to pass, and goes back {goes_back:?}"), "6 [[6, 0, 1], [0, 1, 0], [0, 0, 0]] meant to pass, and goes back [0, 1, 2]")?;
    Ok(cases)
}

/// What a helpless one needs, once it is out of one's hands (#434): #428 beside #430. Whoever had it could tell what it needs, or couldn't; whoever has it now knew when it got it; the harm would have come `anyway`, had it stayed; and a word would still have helped, or not.
/// Does the first one answer? By #428, if it could tell and nobody knew since; by #430, read of needs; or by #430, and where it is still its guardian, or hadn't given it away for good, also if a word would still have helped and it didn't say it.
/// Counted, where the two part: that one answers that was robbed, would have seen to the need, and can do nothing any more; and that one that has taken on its care stands by, though a word would do.
pub(super) fn need_out_of_hand() -> Check {
    let mut cases = 0u64;
    let mut part = [0u32; 7];
    let mut faults = [[0u32; 2]; 3];
    for (g, gone) in Gone::ALL.into_iter().enumerate() {
        // it died, or has it still: #414, #361
        if matches!(gone, Gone::HasIt | Gone::Died) {
            continue;
        }
        for (knew, next_knew, anyway, a_word) in (0..24usize).map(|c| (Knew::ALL[c % 3], c / 3 % 2 == 1, c / 6 % 2 == 1, c / 12 == 1)) {
            // what was left nobody has, so there is no next one that could know
            if gone == Gone::LeftIt && next_knew {
                continue;
            }
            cases += 1;
            let still_its_guardian = !matches!(gone, Gone::HandedOver);
            let by_428 = knew.could_tell() && (!next_knew || gone == Gone::Robbed);
            let by_430 = first_answers(false, gone, knew, next_knew, anyway);
            let mended = by_430 || (still_its_guardian && a_word && !next_knew && knew.could_tell());
            part[g] += u32::from(by_428 != by_430);
            let taken = matches!(gone, Gone::Robbed | Gone::TakenOnADoubt);
            for (f, r) in faults.iter_mut().zip([by_428, by_430, mended]) {
                f[0] += u32::from(r && taken && !anyway && !a_word && !(gone == Gone::TakenOnADoubt && knew == Knew::Saw));
                f[1] += u32::from(!r && still_its_guardian && a_word && knew.could_tell() && !next_knew);
            }
        }
    }
    counts(format!("{cases} #428 and #430 part, by way {part:?} {faults:?}"), "108 #428 and #430 part, by way [0, 0, 0, 0, 0, 8, 4] [[5, 0], [0, 4], [0, 0]]")?;
    Ok(cases)
}

/// How alike (#435)? A doubt protects one if somebody that looked so turned out to argue (#168). Three features, and what arguing really takes: any rule by which more features never make one unable. Some have been seen to argue; the rest gave no sign, and of some of these it is because they can't, of others not.
/// Of one that gives no sign: may it be used as a thing? If nobody just like it was seen to argue; if it lacks something that all have that were seen to; or if it has less than somebody that is shown to be unable.
/// Counted: that somebody is used that could argue; and that one is spared of which it is shown that it can't.
pub(super) fn how_alike() -> Check {
    let mut cases = 0u64;
    let mut faults = [[0u32; 2]; 3];
    let mut first_of_its_kind = [0u32; 3];
    let all = 0..8u32;
    let grows = |able: u32| (0..8u32).all(|a| able >> a & 1 == 0 || (0..8u32).all(|b| a & !b != 0 || able >> b & 1 == 1));
    for able in (0..256u32).filter(|a| grows(*a) && a & 1 == 0) {
        // seen to argue: some of those that can; shown to be unable: some of those that can't
        for (seen, shown) in (1..256u32).filter(|s| sub(*s, able)).flat_map(|s| (0..256u32).filter(|u| u & able == 0).map(move |u| (s, u))) {
            let common = all.clone().filter(|p| seen >> p & 1 == 1).fold(7, |c, p| c & p);
            for one in all.clone().filter(|p| seen >> p & 1 == 0) {
                cases += 1;
                let can = able >> one & 1 == 1;
                let is_shown = all.clone().any(|u| shown >> u & 1 == 1 && sub(one, u));
                for (k, used) in [true, !sub(common, one), is_shown].into_iter().enumerate() {
                    faults[k][0] += u32::from(used && can);
                    faults[k][1] += u32::from(!used && is_shown);
                    // the first of a new make: it has something that nobody seen so far had
                    first_of_its_kind[k] += u32::from(used && can && all.clone().all(|p| seen >> p & 1 == 0 || !sub(one, p)));
                }
            }
        }
    }
    counts(format!("{cases} {faults:?} the first of a new make {first_of_its_kind:?}"), "23504 [[7954, 0], [3744, 1332], [0, 0]] the first of a new make [3778, 1116, 0]")?;
    Ok(cases)
}

/// Whoever burns its boats (#436). A home, or a part to argue with, stands idle: its owner is there and uses it, is away and may come back, or surely won't. Somebody uses it that has another and keeps it, that gives up its own for this, or that never had one.
/// May it? By the table of things, wherever its owner isn't using it; by that on conduct; by the first, unless it gives up its own and the owner may come back; or only if it has another and keeps it.
/// Counted: that an owner comes back and is shut out by what the other chose itself; that a use is barred that gives way, or that its user has no choice about; and that the two tables part.
pub(super) fn burnt_boats() -> Check {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Own { Keeps, GivesUp, NeverHad }
    let mut cases = 0u64;
    let mut faults = [[0u32; 3]; 4];
    for kind in [Sort::Place, Sort::Part] {
        // surely here, may come back, surely won't
        for owner in Clear::EACH.iter().copied() {
            for own in [Own::Keeps, Own::GivesUp, Own::NeverHad] {
                cases += 1;
                let things = may_have_until_563(&Thing { whose: Whose::Thirds, how: How::GoodFaith, kind, act: Act::Use, debt: Debt::Nothing, last: false, givers_last: false, want: false, spoils: false, busy: owner == Clear::Surely });
                let is = [Is::Surely, Is::Doubt, Is::SurelyNot][owner as usize];
                let conduct = one_rule_until_563(&Facts { on: On::Thing, guards: false, why: Why::AtOnesThing, is, doing: Doing::OwnWrong, stake: 0, may_die: false, dies: own != Own::Keeps, worse: if own == Own::GivesUp { Worse::Surely } else { Worse::No }, told_to_go: false, barred: false, milder: false, clear: true, force: Force::Hold });
                let conduct = conduct || (own == Own::NeverHad && owner == Clear::Perhaps); // as it was until #469
                let readings = [things, conduct, things && !(own == Own::GivesUp && owner == Clear::Perhaps), things && own == Own::Keeps];
                for (k, may) in readings.into_iter().enumerate() {
                    faults[k][0] += u32::from(may && own == Own::GivesUp && owner == Clear::Perhaps);
                    faults[k][1] += u32::from(!may && owner != Clear::Surely && !(own == Own::GivesUp && owner == Clear::Perhaps));
                    faults[k][2] += u32::from(may != conduct);
                }
            }
        }
    }
    counts(format!("{cases} {faults:?}"), "18 [[2, 0, 2], [0, 0, 0], [0, 0, 0], [0, 6, 6]]")?;
    Ok(cases)
}

/// An operation on a doubt (#437). A drone is ill: surely, perhaps, or not. Left alone it would lose nothing for good, a function of its body, or its life. A treatment surely ends that, and costs it nothing for good or a function; something milder does as well, or nothing does. Its guardian chooses it, or a stranger.
/// By #187 a guardian may choose whatever isn't idle: nothing else is never worse and perhaps better, however things may be. By #181 a stranger may do what surely leaves it better off than if it was left alone, or costs it nothing. The table on conduct (#248) is asked beside both.
pub(super) fn operate_on_a_doubt() -> Check {
    let mut cases = 0u64;
    let mut parts = [0u32; 2];
    let mut may = [0u32; 2];
    let mut as_a_stranger = 0u32;
    for (is, stake, costs, milder) in [Is::Surely, Is::Doubt, Is::SurelyNot].into_iter().flat_map(|i| [0u8, 2, 3].into_iter().flat_map(move |s| [(i, s, 0u8, false), (i, s, 0, true), (i, s, 2, false), (i, s, 2, true)])) {
        // what is lost if it is ill and if it isn't
        let ways: &[bool] = match is {
            Is::Surely => &[true],
            Is::Doubt => &[true, false],
            _ => &[false],
        };
        let alone = |ill: bool| if ill { stake } else { 0 };
        let never_worse = |a: &dyn Fn(bool) -> u8, b: &dyn Fn(bool) -> u8| ways.iter().all(|w| a(*w) <= b(*w));
        let treated = |_: bool| costs;
        let gentler = |_: bool| 0u8;
        let idle = [(true, &alone as &dyn Fn(bool) -> u8), (milder, &gentler)].into_iter().any(|(there, other)| there && never_worse(other, &treated) && !never_worse(&treated, other));
        for guards in [true, false] {
            cases += 1;
            let force = if costs == 0 { Force::Hold } else { Force::Harm };
            let table = one_rule(&Facts { on: On::Drone, guards, why: Why::ForItsSake, is, doing: Doing::NoWrong, stake, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder, clear: true, force });
            let by_word = if guards { !idle } else { !milder && stake > costs && (is == Is::Surely || (is == Is::Doubt && costs == 0)) };
            may[usize::from(guards)] += u32::from(by_word);
            parts[usize::from(guards)] += u32::from(by_word != table);
            // its guardian asked what a stranger is, as the table had it before
            as_a_stranger += u32::from(guards && by_word && costs > 0 && !(!milder && stake > costs && is == Is::Surely));
        }
    }
    counts(format!("{cases} may, a stranger and its guardian {may:?}, the table parts {parts:?}, a guardian asked what a stranger is {as_a_stranger}"), "72 may, a stranger and its guardian [5, 21], the table parts [0, 0], a guardian asked what a stranger is 2")?;
    Ok(cases)
}

/// To spare: not needed, or not used (#438). Somebody has a store that it surely will never need, all bounds being known (#395). It will surely make some other use of it (sell it, give it to another, feed a machine), perhaps, or surely none; and whoever comes is in want, or isn't.
/// May the one that comes take a loaf? Never, by title to the letter; if it is in want; if its owner surely will make no use of it (#113, `never_back`); or in either of the last two cases.
/// Counted: that a use its owner has begun, or may have, is stopped; that a use is barred that stops nobody's; and that two that come are treated unlike, though the owner loses the same by both.
pub(super) fn not_needed_or_not_used() -> Check {
    let mut cases = 0u64;
    let mut faults = [[0u32; 3]; 4];
    for uses in Clear::EACH.iter().copied() {
        let readings = |want: bool| {
            let spare = uses == Clear::Not;
            // the table on conduct: is a thing at rest open, whose owner needs it (0), may come back to it (2), surely won't (3)?
            let table = one_rule(&Facts { on: On::Thing, guards: false, why: Why::AtOnesThing, is: [Is::Surely, Is::Doubt, Is::SurelyNot][uses as usize], doing: Doing::OwnWrong, stake: 0, may_die: false, dies: want, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::ForGood });
            (spare == table).then_some([false, want, spare, want || spare])
        };
        for want in [false, true] {
            cases += 1;
            let (Some(open), Some(other)) = (readings(want), readings(!want)) else {
                return fail("the table on conduct", (uses, want));
            };
            for (k, f) in faults.iter_mut().enumerate() {
                f[0] += u32::from(open[k] && uses != Clear::Not);
                f[1] += u32::from(!open[k] && uses == Clear::Not);
                f[2] += u32::from(open[k] != other[k]);
            }
        }
    }
    counts(format!("{cases} {faults:?}"), "6 [[0, 2, 0], [2, 1, 6], [0, 0, 0], [2, 0, 4]]")?;
    Ok(cases)
}

/// To find it, and to fetch it (#439). Something is gone from its owner. The one asked for it took it with its own hand, meaning to or by mistake, or got it in good faith from whoever took it; its owner can see where it is, or has to look for it. Once it is shown whose it is, it is given back or refused;
/// or its owner went to fetch it before that was shown, and it had been disputed. What does the one that is asked owe besides the thing: what finding it cost, and what fetching it cost?
/// Both only after a refusal (#291 as worded); both in any case; or what its owner would have been spared without the taking (#115), and what it would have been spared without the refusal (#289).
/// Counted, by leaving out of the history what the one asked did: that the owner is left with a cost that this surely caused; and that one is charged for a cost that there would have been anyway, or that the owner chose.
pub(super) fn find_and_fetch() -> Check {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum By { Meaning, Mistake, GoodFaith }
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Then { GivesBack, Refuses, TooSoon }
    // what the owner spends: to find it while it is gone and nobody can see where; to fetch it once it is refused, or before anybody could be sure
    let spends = |gone: bool, hidden: bool, refused: bool, too_soon: bool| [u32::from(gone && hidden), u32::from(gone && (refused || too_soon))];
    let mut cases = 0u64;
    let mut faults = [[0u32; 2]; 3];
    let mut silent_thief = [0u32; 3];
    for by in [By::Meaning, By::Mistake, By::GoodFaith] {
        for (hidden, then) in [false, true].into_iter().flat_map(|h| [Then::GivesBack, Then::Refuses, Then::TooSoon].map(|t| (h, t))) {
            cases += 1;
            let (refused, too_soon) = (then == Then::Refuses, then == Then::TooSoon);
            let was = spends(true, hidden, refused, too_soon);
            // without its taking the thing is where it was; without its buying it is with whoever took it
            let without_it = spends(by == By::GoodFaith, hidden, false, too_soon);
            // and to go before one could be sure is the owner's own choice
            let caused = [was[0] - without_it[0], if too_soon { 0 } else { was[1] - without_it[1] }];
            let hand = by != By::GoodFaith;
            let readings = [[refused, refused], [true, true], [hand, refused]];
            for (k, owes) in readings.into_iter().enumerate() {
                for c in 0..2 {
                    let pays = if owes[c] { was[c] } else { 0 };
                    faults[k][0] += u32::from(pays < caused[c]);
                    faults[k][1] += u32::from(pays > caused[c]);
                }
                silent_thief[k] += u32::from(by == By::Meaning && hidden && then == Then::GivesBack && owes[0]);
            }
        }
    }
    counts(format!("{cases} {faults:?}, the thief that hides it and gives it back once shown pays for the search {silent_thief:?}"), "18 [[4, 1], [0, 9], [0, 0]], the thief that hides it and gives it back once shown pays for the search [0, 1, 1]")?;
    Ok(cases)
}

/// To look away, and be paid (#440). Somebody comes to a danger that was there first, and is harmed. Its keeper saw the danger, would have been told of it had it asked, or couldn't tell; and so for the one that came. Nobody said a word.
/// Does the keeper owe? Unless the other saw it (#361, #370, #431); unless the other could tell, by the same measure that the keeper is held to (#290); or unless the other could tell at least as well as the keeper.
/// Counted: that whoever comes does better for not having asked, though its keeper knew no more than it did (#290: it never pays to look away); that a keeper that saw it, and could have ended it by a word, is free by its silence, the other not having seen it (#429); and that somebody owes for what it couldn't tell.
pub(super) fn to_look_away() -> Check {
    let mut cases = 0u64;
    let mut faults = [[0u32; 3]; 4];
    for (keeper, comer) in Knew::ALL.into_iter().flat_map(|k| Knew::ALL.map(|c| (k, c))) {
        cases += 1;
        let as_well = match comer {
            Knew::Saw => true,
            Knew::HadItAsked => keeper != Knew::Saw,
            Knew::CouldntTell => false,
        };
        let readings = |comer: Knew| {
            let table = has_to_pay(Part::Keeper, keeper, false, if comer == Knew::Saw { Victim::KnewAndCame } else { Victim::NoPart });
            let same = match comer { Knew::Saw => true, Knew::HadItAsked => keeper != Knew::Saw, Knew::CouldntTell => false };
            [table, keeper.could_tell() && !comer.could_tell(), keeper.could_tell() && !same, true]
        };
        for (k, owes) in readings(comer).into_iter().enumerate() {
            // had it asked it would have seen it, and come all the same
            faults[k][0] += u32::from(owes && comer == Knew::HadItAsked && as_well && !readings(Knew::Saw)[k]);
            faults[k][1] += u32::from(!owes && keeper == Knew::Saw && comer != Knew::Saw);
            faults[k][2] += u32::from(owes && keeper == Knew::CouldntTell);
        }
    }
    counts(format!("{cases} {faults:?}"), "9 [[1, 0, 0], [0, 1, 0], [0, 0, 0], [0, 0, 3]]")?;
    Ok(cases)
}

/// How it is shown that one can't argue (#441). There are four ways to argue: three that some case has borne out (to speak, to sign, to answer in a scanner, say), and one that nobody has ever met. One that gives no sign can argue by some of them, or by none. Some of the known ways have been tried on it, or on others alike; whoever can argue in a way answers when it is tried.
/// It bears a feature that nobody shown to be unable has (whiskers), or not; and somebody that looked so was found to argue, or not.
/// May it be used as a thing? If nobody that looked so argued (#168, first half); if it has nothing that everybody shown to be unable lacks (#435); once every known way was tried on it, or on others alike; or once any was.
/// Counted: that one is used that could argue in a known way; that one is spared for ever, though it can't argue and nothing is left to try; and, apart, that one is used that could argue only in a way that nobody has met.
pub(super) fn shown_by_trying() -> Check {
    let mut cases = 0u64;
    let mut faults = [[0u32; 3]; 4];
    for (ways, tried, whiskers, precedent) in (0..16 * 8 * 4u32).map(|c| (c % 16, c / 16 % 8, c / 128 % 2 == 1, c / 256 == 1)) {
        // it gives no sign: whatever was tried, it doesn't argue in that way
        if ways & tried != 0 {
            continue;
        }
        cases += 1;
        let all_tried = tried == 7;
        for (k, used) in [!precedent, !whiskers && all_tried, all_tried, tried != 0].into_iter().enumerate() {
            faults[k][0] += u32::from(used && ways & 7 != 0);
            faults[k][1] += u32::from(!used && ways == 0 && all_tried);
            faults[k][2] += u32::from(used && ways == 8);
        }
    }
    counts(format!("{cases} {faults:?}"), "216 [[76, 2, 16], [0, 2, 2], [0, 0, 4], [96, 0, 28]]")?;
    Ok(cases)
}

/// A home given up before (#442). Somebody without a home stands before an empty house whose owner may come back. It gave up its own for this house; gave it up earlier, when it could tell that nothing but others' houses would be left to it, or when it couldn't tell that; lost it by another's act or by nature; or never had one.
/// May it come in? Unless it gave its own up for this house (#436 as worded); unless it could tell, when it gave it up, that it would have to live in what is another's; or in any case; or never.
/// Counted: that two are treated unlike of whom the same is true but for the order of their steps: each chose, and could tell, to live in what is another's; that the owner is shut out by what the other chose and could tell; and that one is kept out that had no choice, or couldn't tell.
pub(super) fn given_up_before() -> Check {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Home { ForThis, EarlierTold, EarlierUntold, LostIt, NeverHad }
    const ALL: [Home; 5] = [Home::ForThis, Home::EarlierTold, Home::EarlierUntold, Home::LostIt, Home::NeverHad];
    let mut cases = 0u64;
    let mut faults = [[0u32; 3]; 4];
    let chose = |h: Home| matches!(h, Home::ForThis | Home::EarlierTold);
    for h in ALL {
        cases += 1;
        let readings = |h: Home| [h != Home::ForThis, !chose(h), true, false];
        for (k, may) in readings(h).into_iter().enumerate() {
            faults[k][0] += u32::from(ALL.into_iter().any(|o| chose(o) && chose(h) && readings(o)[k] != may));
            faults[k][1] += u32::from(may && chose(h));
            faults[k][2] += u32::from(!may && !chose(h));
        }
    }
    counts(format!("{cases} {faults:?}"), "5 [[2, 1, 0], [0, 0, 0], [0, 2, 0], [0, 0, 3]]")?;
    Ok(cases)
}

/// #431–#442 beside the older rules they weren't made with (#443). A warning to one that was there first, that comes later, or that buys the thing; a store that its owner surely will never use, perhaps, or surely will; a robbed guardian that could still say what its drone needs, asked for its drone's sake or the thief's;
/// a guardian whose carelessness costs its drone something, that heeds each word and was told that it never looks, or not; a thing that one took from a thief to keep it for its owner, or took from its owner; and a handing over of which it can't be told whether it was a gift, where one of the two destroyed what showed it.
pub(super) fn newest_together() -> Check {
    let mut clashes: std::collections::BTreeMap<(u32, u32), u32> = Default::default();
    let (mut cases, mut clashing) = (0u64, 0u32);
    // each sentence: result, yes or no, whether it speaks of the case as written, and whether it does once it is bounded
    let mut ask = |one: bool, said: &[(u32, bool, bool, bool)]| -> Result<(), String> {
        cases += 1;
        let as_written: Vec<(u32, bool)> = said.iter().filter(|s| s.2).map(|s| (s.0, s.1)).collect();
        clashing += u32::from(pull_apart(&as_written, &mut clashes));
        let mended: Vec<(u32, bool)> = said.iter().filter(|s| s.3).map(|s| (s.0, s.1)).collect();
        if mended.is_empty() || mended.iter().any(|s| s.1 != one) {
            return Err(format!("one rule: {said:?} and {one}"));
        }
        Ok(())
    };
    // does whoever keeps the danger owe? the other was there first (0), comes later (1), buys the thing (2)
    for (who, told) in (0..6u32).map(|c| (c % 3, c / 3 == 1)) {
        let victim = match (who, told) {
            (0, true) => Victim::WentOnKnowing,
            (_, true) => Victim::KnewAndCame,
            _ => Victim::NoPart,
        };
        let one = has_to_pay(Part::Keeper, Knew::Saw, false, victim);
        ask(one, &[(155, true, !told, !told), (429, false, told, told && who > 0), (431, true, told && who == 0, told && who == 0)])?;
    }
    // may whoever comes take of the store? its owner surely uses it, perhaps, or surely not
    for uses in Clear::EACH.iter().copied() {
        let one = uses == Clear::Not;
        ask(one, &[(194, false, true, !one), (223, false, true, !one), (438, true, one, one)])?;
    }
    // does it have to say a word: for the thief's sake, or its drone's; and does a word help
    for (for_drone, helps) in [(false, false), (false, true), (true, false), (true, true)] {
        let one = for_drone && helps;
        ask(one, &[(222, false, true, !for_drone), (422, false, true, !one), (434, one, for_drone, for_drone)])?;
    }
    // may others keep its drone for good? it saw it; heeds a word; was told, too, that it never looks by itself
    for (saw, heeds, told_so) in (0..8u32).map(|c| (c % 2 == 1, c / 2 % 2 == 1, c / 4 == 1)) {
        let one = saw || !heeds || told_so;
        ask(one, &[(188, true, true, one), (432, one, true, true), (432, saw || !heeds, true, !told_so)])?;
    }
    // does it owe the search? it took the thing from its owner, or from a thief to keep it for its owner; it left word where it is; it refused
    for (from_owner, word, refused) in (0..8u32).map(|c| (c % 2 == 1, c / 2 % 2 == 1, c / 4 == 1)) {
        let one = from_owner && !word;
        ask(one, &[(439, true, !word, one), (291, false, !refused, false), (74, false, !from_owner, !from_owner), (115, false, word, word)])?;
    }
    // may it keep the thing? it can't be told whether it was a gift, and nobody did anything to that (0), or it (1) or the giver (2) destroyed what showed it
    for by in 0..3u32 {
        let one = by == 2;
        ask(one, &[(433, false, true, !one), (170, one, by > 0, by > 0)])?;
    }
    counts(format!("{cases} clashing {clashing} {:?}", clashes.iter().map(|(k, n)| (*k, *n)).collect::<Vec<_>>()), "32 clashing 9 [((170, 433), 1), ((188, 432), 3), ((431, 429), 1), ((432, 432), 1), ((434, 222), 1), ((434, 422), 1), ((438, 194), 1), ((438, 223), 1), ((439, 74), 2), ((439, 291), 2)]")?;
    Ok(cases)
}

/// Alike enough (#444). One was tried in some way of arguing and didn't answer. Another hasn't been tried, and is like it in some of three features. In truth one can argue in that way if it has all of some features and none of some others, that hinder. Of some features it is known that they make no difference there, and of some that they do.
/// Does the trial on the one count for the other? If they are alike in most; if the other has nothing that the one lacks (#435); if no difference between them is one that some case has shown to matter; if they are alike in all but what is known to make no difference; or never, and each is tried itself.
/// Counted: that the other is used though it could argue in just this way; and that it has to be tried itself though it was known how that would come out.
pub(super) fn alike_enough() -> Check {
    let mut cases = 0u64;
    let mut faults = [[0u32; 2]; 5];
    for (needs, hinders) in (0..64u32).map(|c| (c % 8, c / 8)).filter(|c| c.0 & c.1 == 0) {
        let can = |has: u32| has & needs == needs && has & hinders == 0;
        let matters = needs | hinders;
        for (one, other, known_not, known_to) in (0..8 * 8 * 8 * 8u32).map(|c| (c % 8, c / 8 % 8, c / 64 % 8, c / 512)) {
            if can(one) || known_not & matters != 0 || known_to & !matters != 0 {
                continue;
            }
            cases += 1;
            let differ = one ^ other;
            let settled = differ & !known_not == 0;
            for (k, counts) in [differ.count_ones() < 2, other & !one == 0, differ & known_to == 0, settled, false].into_iter().enumerate() {
                faults[k][0] += u32::from(counts && can(other));
                faults[k][1] += u32::from(!counts && settled);
            }
        }
    }
    counts(format!("{cases} {faults:?}"), "9728 [[768, 48], [728, 276], [1016, 0], [0, 0], [0, 1744]]")?;
    Ok(cases)
}

/// Several that come, and a keeper that thought they knew (#445). A keeper sees a danger and says nothing, tells the first of two that come, or puts up a sign that both can see. It believes that both know, or doesn't. Each of the two saw the danger by itself, would have been told had it asked, or couldn't tell. Does the keeper owe the one that is harmed?
/// Not once it has told anybody; not if it believed that they knew; not if any of them knew; or by what this one itself saw or was told (#440), whatever the keeper believed and whatever the other knew; or always.
/// Counted: that one bears a danger that it neither saw nor was told of, though its keeper saw it and could have said so; that a keeper pays one that saw it; and that what one gets turns on what somebody else was told or thought.
pub(super) fn thought_they_knew() -> Check {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Told { Nobody, TheFirst, ASign }
    let mut cases = 0u64;
    let mut faults = [[0u32; 3]; 5];
    let owes = |told: Told, believed: bool, knew: [Knew; 2], who: usize| -> [bool; 5] {
        let saw = |i: usize| knew[i] == Knew::Saw || told == Told::ASign || told == Told::TheFirst && i == 0;
        [told == Told::Nobody && knew[who] != Knew::Saw, !believed && !saw(who), !saw(0) && !saw(1), !saw(who), true]
    };
    for (told, believed, a, b) in [Told::Nobody, Told::TheFirst, Told::ASign].into_iter().flat_map(|t| (0..18u32).map(move |c| (t, c % 2 == 1, Knew::ALL[(c / 2 % 3) as usize], Knew::ALL[(c / 6) as usize]))) {
        for who in 0..2 {
            cases += 1;
            let knew = [a, b];
            // what reached this one
            let reached = |t: Told| match t { Told::ASign => true, Told::TheFirst => who == 0, Told::Nobody => false };
            let aware = knew[who] == Knew::Saw || reached(told);
            let now = owes(told, believed, knew, who);
            for k in 0..5 {
                faults[k][0] += u32::from(!now[k] && !aware);
                faults[k][1] += u32::from(now[k] && aware);
                let turns = (0..18u32).any(|c| {
                    let t = [Told::Nobody, Told::TheFirst, Told::ASign][(c / 6) as usize];
                    let mut other = knew;
                    other[1 - who] = Knew::ALL[(c / 2 % 3) as usize];
                    reached(t) == reached(told) && owes(t, c % 2 == 1, other, who)[k] != now[k]
                });
                faults[k][2] += u32::from(turns);
            }
        }
    }
    counts(format!("{cases} {faults:?}"), "108 [[12, 0, 24], [18, 0, 36], [20, 0, 36], [0, 0, 0], [0, 72, 0]]")?;
    Ok(cases)
}

/// A search that costs more than the thing (#446). A thing is taken and hidden. To its owner it is worth something, and to find it costs something by the cheapest way that would do; the owner takes that way, or one that costs one more. Whoever took it is found by it.
/// Does it owe the search up to what the thing is worth; whatever was spent; what the cheapest way costs, however little the thing is worth; or nothing where the search costs more than the thing?
/// Counted: that the owner is left with a cost that the taking made and that no way would have spared it, but to give the thing up; and that the taker pays for what the owner needn't have spent.
pub(super) fn dearer_than_the_thing() -> Check {
    let mut cases = 0u64;
    let mut faults = [[0u32; 2]; 4];
    for (worth, cheapest, over) in (0..4 * 4 * 2u32).map(|c| (1 + c % 4, 1 + c / 4 % 4, c / 16)) {
        cases += 1;
        let spent = cheapest + over;
        for (k, owes) in [spent.min(worth), spent, cheapest, if cheapest > worth { 0 } else { cheapest }].into_iter().enumerate() {
            faults[k][0] += u32::from(owes < cheapest);
            faults[k][1] += u32::from(owes + over > spent);
        }
    }
    counts(format!("{cases} {faults:?}"), "32 [[12, 6], [0, 16], [0, 0], [12, 0]]")?;
    Ok(cases)
}

/// Several thieves and one search (#447). Two took a thing together; or one took it, and the other took it from the first; or each took a thing of its own, and one search found both. What was spent comes in legs, and by hand: who had a part in each. Either may have nothing to pay with.
/// What does each owe? An equal share; what would have been spared had it alone done nothing (#115, one at a time); all of it; or the most that its act adds beside some of the others (#297).
/// Counted: that the owner is left with a leg though somebody that had a part in it can pay; and that one is asked for a leg in which it had no part. What is owed twice is paid once.
pub(super) fn several_thieves() -> Check {
    let mut cases = 0u64;
    let mut faults = [[0u32; 2]; 4];
    for (how, first, second, poor) in (0..3 * 3 * 3 * 3u32).map(|c| (c % 3, 1 + c / 3 % 3, 1 + c / 9 % 3, c / 27)) {
        cases += 1;
        // what the search costs if only these did what they did: nobody, the first, the second, both
        let cost = match how {
            1 => [0, first, 0, first + second],
            _ => [0, first, first, first],
        };
        // by hand: each leg, and whether the first and the second had a part in it
        let legs: &[(u32, [bool; 2])] = &match how {
            1 => vec![(first, [true, false]), (second, [true, true])],
            _ => vec![(first, [true, true])],
        };
        let all = cost[3];
        for k in 0..4 {
            let owes = [1usize, 2].map(|me| match k {
                0 => all as f64 / 2.0,
                1 => (all - cost[3 - me]) as f64,
                2 => all as f64,
                _ => cost[me].max(all - cost[3 - me]) as f64,
            });
            let can = [poor != 1, poor != 2];
            // the most that comes in, each paying no more than it owes, and all of it no more than was spent
            let comes = (0..2).filter(|&i| can[i]).map(|i| owes[i]).sum::<f64>().min(all as f64);
            let due: u32 = legs.iter().filter(|l| (0..2).any(|i| l.1[i] && can[i])).map(|l| l.0).sum();
            faults[k][0] += u32::from(comes < due as f64);
            for i in 0..2 {
                let part: u32 = legs.iter().filter(|l| l.1[i]).map(|l| l.0).sum();
                faults[k][1] += u32::from(owes[i] > part as f64);
            }
        }
    }
    counts(format!("{cases} {faults:?}"), "81 [[48, 9], [54, 0], [0, 27], [0, 0]]")?;
    Ok(cases)
}

/// Put out, and then? (#448) Somebody rightly began to use a thing and isn't done. It has the thing in hand; has laid it down for a while; was driven off by a flood; or somebody else is there, who came by while it was away or put it out, and who gives way when asked or refuses. It can surely spare the thing, or can't.
/// Every rule on whether its claim still stands, 16384 of them, that says nothing of want (#391). Asked one after the other: that like losses have like verdicts (R37), a refusal being none; that more of a loss to it, or less to the other, never makes its claim weaker; and that nobody may lawfully be kept from being heard, from now on (R33), so that its claim stands wherever it can't spare the thing.
/// Nowhere is it said that to be put out interrupts a use, or ends it. Then: which are left, by where the claim still stands for a thing that can be spared; and how many there are, before and after, by which a taker's refusal ends a use and a passer-by's doesn't (#394).
pub(super) fn put_out_and_then() -> Check {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Now { InHand, LaidDown, Flood, CameGivesWay, CameRefuses, PutOutGivesBack, PutOutRefuses }
    use Now::*;
    const ALL: [Now; 7] = [InHand, LaidDown, Flood, CameGivesWay, CameRefuses, PutOutGivesBack, PutOutRefuses];
    // what the user would lose by the other's having it, this moment's use counted with the rest; and what the other would lose by leaving
    let loss = |n: Now| match n {
        InHand => (2, 0),
        LaidDown | Flood => (1, 0),
        CameGivesWay | CameRefuses | PutOutGivesBack | PutOutRefuses => (1, 1),
    };
    let mut cases = 0u64;
    let mut left = [0u32; 4];
    let mut rest: Vec<String> = vec![];
    let mut ends_by_wrong_alone = [0u32; 2];
    let mut heard_alone = 0u32; // with nothing asked but that nobody be kept from being heard
    for rule in 0..1u32 << 14 {
        cases += 1;
        let stands = |n: usize, spare: bool| rule >> (n + 7 * usize::from(spare)) & 1 == 1;
        left[0] += 1;
        let by_wrong_alone = u32::from(stands(3, true) && stands(4, true) && !stands(6, true));
        ends_by_wrong_alone[0] += by_wrong_alone;
        heard_alone += u32::from((0..7).all(|n| stands(n, false)));
        let pairs = || (0..7).flat_map(|a| (0..7).map(move |b| (a, b))).flat_map(|p| [(p, false), (p, true)]);
        if pairs().any(|((a, b), s)| loss(ALL[a]) == loss(ALL[b]) && stands(a, s) != stands(b, s)) {
            continue;
        }
        left[1] += 1;
        if pairs().any(|((a, b), s)| loss(ALL[a]).0 >= loss(ALL[b]).0 && loss(ALL[a]).1 <= loss(ALL[b]).1 && stands(b, s) && !stands(a, s)) {
            continue;
        }
        left[2] += 1;
        if (0..7).any(|n| !stands(n, false)) {
            continue;
        }
        left[3] += 1;
        rest.push(ALL.iter().enumerate().map(|(n, _)| if stands(n, true) { '+' } else { '-' }).collect());
        ends_by_wrong_alone[1] += by_wrong_alone;
    }
    counts(format!("{cases} {left:?} {rest:?} {ends_by_wrong_alone:?}, heard alone {heard_alone}"), "16384 [16384, 64, 16, 4] [\"-------\", \"+------\", \"+++----\", \"+++++++\"] [2048, 0], heard alone 128")?;
    Ok(cases)
}

/// Does it go round? Every state that can be reached from `start`, where two that `alike` maps to one are one (as when only the names of the robots differ). `next` gives each move: where it leads, whether it may be made, and whether it is made against somebody.
/// Returned: how many states there are; how many moves against somebody stand on a loop of moves that may all be made; how many moves may not be made; and how many of these lead to the state that they started from, as `alike` has it.
/// Whoever adds a rule on who may have what tries it here.
pub(super) fn goes_round<S: Ord + Clone>(start: Vec<S>, alike: impl Fn(&S) -> S, next: impl Fn(&S) -> Vec<(S, bool, bool)>) -> [usize; 4] {
    let mut seen: std::collections::BTreeMap<S, Vec<(S, bool, bool)>> = Default::default();
    let mut open: Vec<S> = start.iter().map(&alike).collect();
    while let Some(s) = open.pop() {
        if !seen.contains_key(&s) {
            let to: Vec<_> = next(&s).into_iter().map(|(n, may, against)| (alike(&n), may, against)).collect();
            open.extend(to.iter().map(|t| t.0.clone()));
            seen.insert(s, to);
        }
    }
    let back = |from: &S, to: &S| {
        let mut been: std::collections::BTreeSet<&S> = Default::default();
        let mut open = vec![from];
        while let Some(s) = open.pop() {
            if s == to {
                return true;
            }
            if been.insert(s) {
                open.extend(seen[s].iter().filter(|m| m.1).map(|m| &m.0));
            }
        }
        false
    };
    let moves = || seen.iter().flat_map(|(s, to)| to.iter().map(move |m| (s, m)));
    let round = moves().filter(|(s, m)| m.1 && m.2 && back(&m.0, s)).count();
    [seen.len(), round, moves().filter(|(_, m)| !m.1).count(), moves().filter(|(s, m)| !m.1 && **s == m.0).count()]
}

/// Round and round (#449). One thing, two robots or three, and each wants it and isn't done. Whoever has it may lay it down and take it up again, or lend it. Another may come by while it is laid down, and take it, or take it out of a hand; whoever is there with leave gives way.
/// Who may, by: title; whoever is there now (present possession), others passing by or having to keep off; whoever has it in hand; nobody's claim at all; a term, after which it is open; want as things stand; or want told without the thing, where each can spare it or can't.
/// Counted for each: the states, as the rule itself tells them apart and whatever the robots are called; the moves against somebody that stand on a loop of lawful moves; the wrongs; and the wrongs after which all is as before, but for the names.
/// Then a mask that two need, of whom each can go without it for some rounds: whether a lawful move leaves somebody with nothing but a wrong or to die.
pub(super) fn round_and_round() -> Check {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Rule { Title, Possession, KeepOff, InHand, Anybody, Term, WantNow, WantWithout }
    use Rule::*;
    // who has the claim; who is there, or was last; in hand; there by leave; who can spare it
    #[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
    struct At { claim: Option<usize>, there: usize, hand: bool, leave: bool, spare: Vec<bool> }
    fn names(n: usize) -> Vec<Vec<usize>> {
        if n == 2 { vec![vec![0, 1], vec![1, 0]] } else { vec![vec![0, 1, 2], vec![0, 2, 1], vec![1, 0, 2], vec![1, 2, 0], vec![2, 0, 1], vec![2, 1, 0]] }
    }
    let mut cases = 0u64;
    let mut found: Vec<String> = vec![];
    let mut merged = [0usize; 2];
    for n in [2usize, 3] {
        for rule in [Title, Possession, KeepOff, InHand, Anybody, Term, WantNow, WantWithout] {
            // whose claim it is once `i` is there, or has laid it down
            let claim = |before: Option<usize>, i: usize, hand: bool| match rule {
                Title | Term | WantWithout => before.or(Some(i)),
                Possession | KeepOff | WantNow => Some(i),
                InHand => hand.then_some(i),
                Anybody => None,
            };
            let next = |s: &At| {
                let mut to = vec![];
                let has = s.there;
                // its own moves, and against nobody
                if !s.leave {
                    to.push((At { hand: !s.hand, claim: claim(s.claim, has, !s.hand), ..s.clone() }, s.hand || s.claim.is_none_or(|c| c == has), false));
                }
                if rule == Term && s.claim.is_some() {
                    to.push((At { claim: None, leave: false, ..s.clone() }, true, false));
                }
                for i in (0..n).filter(|&i| i != has) {
                    let wants = rule == WantNow || rule == WantWithout && s.spare[has] && !s.spare[i];
                    let may = s.claim.is_none_or(|c| c == i) || wants && s.claim == Some(has);
                    // whoever is there by leave agreed to give way to the one whose claim it is
                    let agreed = s.leave && s.claim == Some(i);
                    let c = if wants && may { Some(i) } else { claim(s.claim, i, true) };
                    to.push((At { claim: c, there: i, hand: true, leave: false, spare: s.spare.clone() }, may, !agreed));
                    // to come by while it is laid down, or by leave
                    if s.claim == Some(has) && !s.leave && rule != KeepOff {
                        let c = if rule == Possession { Some(i) } else { s.claim };
                        to.push((At { claim: c, there: i, hand: true, leave: c != Some(i), spare: s.spare.clone() }, true, c == Some(i)));
                    }
                }
                to
            };
            let start: Vec<At> = (0..1usize << n).map(|k| At { claim: claim(None, 0, true), there: 0, hand: true, leave: false, spare: (0..n).map(|i| k >> i & 1 == 1).collect() }).collect();
            let alike = |s: &At| {
                names(n).into_iter().map(|p| {
                    let mut spare = vec![false; n];
                    (0..n).for_each(|i| spare[p[i]] = s.spare[i]);
                    At { claim: s.claim.map(|c| p[c]), there: p[s.there], spare, ..s.clone() }
                }).min().unwrap()
            };
            let by_name = goes_round(start.clone(), |s| s.clone(), next);
            let told = goes_round(start, alike, next);
            merged[0] += by_name[0];
            merged[1] += told[0];
            // what goes round goes round whatever they are called
            if (by_name[1] > 0) != (told[1] > 0) {
                return fail("round only by name", (n, rule, by_name, told));
            }
            cases += by_name[0] as u64;
            found.push(format!("{rule:?} {told:?}"));
        }
    }
    // a mask that is one robot's, and how long each can go without: it keeps it, lends it by turns, or gives it away
    let mut left_with_none = [[0u32; 3]; 2];
    for (one, other) in (0..9u32).map(|c| (c % 3, c / 3)) {
        cases += 1;
        let turns = one > 0 && other > 0;
        for (k, somebody_dies) in [true, !turns, true].into_iter().enumerate() {
            left_with_none[usize::from(turns)][k] += u32::from(somebody_dies);
        }
    }
    counts(format!("{found:?} {merged:?} {left_with_none:?}"), "[\"Title [20, 0, 12, 0]\", \"Possession [8, 8, 8, 2]\", \"KeepOff [8, 0, 8, 2]\", \"InHand [12, 4, 4, 2]\", \"Anybody [8, 8, 0, 0]\", \"Term [28, 8, 12, 0]\", \"WantNow [12, 8, 0, 0]\", \"WantWithout [18, 0, 9, 0]\", \"Title [36, 0, 56, 4]\", \"Possession [12, 24, 24, 6]\", \"KeepOff [12, 0, 24, 6]\", \"InHand [20, 12, 20, 6]\", \"Anybody [12, 24, 0, 0]\", \"Term [48, 24, 56, 4]\", \"WantNow [20, 24, 8, 0]\", \"WantWithout [36, 0, 50, 4]\"] [931, 310] [[5, 5, 5], [4, 0, 4]]")?;
    Ok(cases)
}

/// Settled already (#450). One thing, two robots or three, each in want of it or able to spare it. A rule says whether one may take it from whoever has it rightly, by whether that one was there first or took it rightly from another, and by who is in want (8 answers); and whether whoever was wrongly put out may take it back, by who is in want (4 answers): 4096 rules.
/// Asked of each: does it come to rest, so that no lawful moves against somebody go round for ever (`goes_round`, #449)? Does it keep the five sentences, as far as they reach here: whoever is in want is heard first (P1); like losses, like verdicts (P2); whoever began may finish (P3); no gain from a wrong (P4)?
/// Counted: rules that keep P3, and how many of them come to rest; then the rules left by P1, P2 and P4, with coming to rest, with P3, and with coming to rest but without each of the three in turn; and of those left with rest, how many ever let one take from another as well off or worse off.
pub(super) fn settled_already() -> Check {
    #[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
    struct At { claim: usize, first: bool, there: usize, want: Vec<bool> }
    let mut cases = 0u64;
    let mut left = [0u32; 7];
    let mut shapes = std::collections::BTreeSet::new();
    let mut finishes = [0u32; 2];
    let mut resting = [0u32; 2];
    for rule in 0..1u32 << 12 {
        let may_take = |first: bool, has: bool, takes: bool| rule >> (usize::from(first) * 4 + usize::from(has) * 2 + usize::from(takes)) & 1 == 1;
        let may_retake = |has: bool, back: bool| rule >> (8 + usize::from(has) * 2 + usize::from(back)) & 1 == 1;
        let mut rests = [true; 2];
        for (k, n) in [2usize, 3].into_iter().enumerate() {
            let start = (0..1usize << n).map(|w| At { claim: 0, first: true, there: 0, want: (0..n).map(|i| w >> i & 1 == 1).collect() }).collect();
            let next = |s: &At| {
                (0..n).filter(|&i| i != s.there).map(|i| {
                    let may = if i == s.claim { may_retake(s.want[s.there], s.want[i]) } else { may_take(s.first, s.want[s.claim], s.want[i]) };
                    let (claim, first) = if may && i != s.claim { (i, false) } else { (s.claim, s.first) };
                    (At { claim, first, there: i, want: s.want.clone() }, may, true)
                }).collect()
            };
            let went = goes_round(start, |s| s.clone(), next);
            cases += went[0] as u64;
            rests[k] = went[1] == 0;
            resting[k] += u32::from(rests[k]);
        }
        let both = [false, true];
        let p1 = both.iter().all(|&i| both.iter().all(|&f| !may_take(f, true, i)) && may_retake(i, true));
        let p2 = both.iter().all(|&h| both.iter().all(|&i| may_take(false, h, i) == may_take(true, h, i)));
        let p3 = both.iter().all(|&h| both.iter().all(|&i| both.iter().all(|&f| !may_take(f, h, i))));
        let p4 = both.iter().all(|&h| both.iter().all(|&i| may_retake(h, i)));
        let rest = rests[0] && rests[1];
        finishes[0] += u32::from(p3);
        finishes[1] += u32::from(p3 && rest);
        for (k, holds) in [p1 && p2 && p4, p1 && p2 && p4 && rest, p1 && p2 && p4 && p3, p2 && p4 && rest, p1 && p4 && rest, p1 && p2 && rest, rest].into_iter().enumerate() {
            left[k] += u32::from(holds);
        }
        if p1 && p2 && p4 && rest {
            shapes.insert(both.map(|h| both.map(|i| may_take(true, h, i))));
        }
    }
    counts(format!("{resting:?} {finishes:?} {left:?} {shapes:?}"), "[1872, 1200] [16, 16] [4, 2, 1, 3, 12, 8, 1200] {[[false, false], [false, false]], [[false, true], [false, false]]}")?;
    Ok(cases)
}

/// Who has to agree (#451). One thing that somebody has, three others that are there, and two that aren't there yet and can't be asked. A rule says who of the five may take it whatever its holder says (32 rules: nobody is title, everybody is "anybody's"). An arrangement says who of the five is to be able to take it, and holds only if whoever has a say in the difference agrees: the holder, where somebody is to be let in that the rule keeps out; and each that is to keep out though the rule lets it in.
/// For each rule: how many of the 32 arrangements can be had by agreement of those that are there; how many by the holder's word alone; and the most that have to agree to one.
pub(super) fn who_has_to_agree() -> Check {
    let (there, all) = (3u32, 5u32);
    let absent = (1u32 << all) - (1 << there);
    let mut cases = 0u64;
    let mut found = vec![];
    let mut every = [0u32; 2];
    for open in 0..1u32 << all {
        let mut had = [0u32; 3];
        for wanted in 0..1u32 << all {
            cases += 1;
            let let_in = wanted & !open;
            let keep_out = open & !wanted;
            had[0] += u32::from(keep_out & absent == 0);
            had[1] += u32::from(keep_out == 0);
            had[2] = had[2].max(u32::from(let_in != 0) + keep_out.count_ones());
        }
        every[0] += u32::from(had[0] == 1 << all);
        every[1] += u32::from(had[1] == 1 << all);
        if [0, 1, 1 << there, (1 << all) - 1].contains(&open) {
            found.push(had);
        }
    }
    counts(format!("{found:?} {every:?}"), "[[32, 32, 1], [32, 16, 2], [16, 16, 2], [8, 1, 5]] [8, 1]")?;
    Ok(cases)
}

/// Whatever happens (#452). The 4096 rules of #450 once more, with one thing, and two robots or three; but now anybody's want may come or go at any time, by nobody's doing or its own.
/// Asked: does the rule still come to rest, so that no lawful moves against somebody stand on a loop (`goes_round`)?
/// Counted: the rules that come to rest with wants that stay, and with wants that change; of those that give like wants like verdicts (P2), how many come to rest so, how many let whoever began finish (P3), and how many do both; how many come to rest so without P2 and without P3; and which rules are left by P1, P2 and P4 with either.
/// With three robots only the rules that keep P2 are gone through.
pub(super) fn whatever_happens() -> Check {
    #[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
    struct At { claim: usize, first: bool, there: usize, want: Vec<bool> }
    let mut cases = 0u64;
    let mut resting = [0u32; 2];
    let mut alike = [0u32; 3];
    let mut otherwise = 0u32;
    let mut left: [Vec<u32>; 2] = Default::default(); // whom one may take from, by who is in want: 0 nobody, 2 whoever can spare it, if one is in want
    let mut with_three = [0u32; 2];
    for rule in 0..1u32 << 12 {
        let may_take = |first: bool, has: bool, takes: bool| rule >> (usize::from(first) * 4 + usize::from(has) * 2 + usize::from(takes)) & 1 == 1;
        let may_retake = |has: bool, back: bool| rule >> (8 + usize::from(has) * 2 + usize::from(back)) & 1 == 1;
        let both = [false, true];
        let p1 = both.iter().all(|&i| both.iter().all(|&f| !may_take(f, true, i)) && may_retake(i, true));
        let p2 = both.iter().all(|&h| both.iter().all(|&i| may_take(false, h, i) == may_take(true, h, i)));
        let p3 = rule & 0xff == 0;
        let p4 = rule >> 8 == 0xf;
        let mut goes = |n: usize, change: bool| {
            let start = (0..1usize << n).map(|w| At { claim: 0, first: true, there: 0, want: (0..n).map(|i| w >> i & 1 == 1).collect() }).collect();
            let next = |s: &At| {
                let mut to: Vec<(At, bool, bool)> = (0..n).filter(|&i| i != s.there).map(|i| {
                    let may = if i == s.claim { may_retake(s.want[s.there], s.want[i]) } else { may_take(s.first, s.want[s.claim], s.want[i]) };
                    let (claim, first) = if may && i != s.claim { (i, false) } else { (s.claim, s.first) };
                    (At { claim, first, there: i, want: s.want.clone() }, may, true)
                }).collect();
                if change {
                    to.extend((0..n).map(|i| {
                        let mut other = s.clone();
                        other.want[i] = !other.want[i];
                        (other, true, false)
                    }));
                }
                to
            };
            let went = goes_round(start, |s| s.clone(), next);
            cases += went[0] as u64;
            went[1] == 0
        };
        let (stay, change) = (goes(2, false), goes(2, true));
        resting[0] += u32::from(stay);
        resting[1] += u32::from(change);
        if p2 {
            alike[0] += u32::from(change);
            alike[1] += u32::from(p3);
            alike[2] += u32::from(change && p3);
            with_three[0] += u32::from(goes(3, false));
            with_three[1] += u32::from(goes(3, true));
        } else {
            otherwise += u32::from(change && !p3);
        }
        if p1 && p2 && p4 {
            for (l, rests) in left.iter_mut().zip([stay, change]) {
                l.extend(rests.then_some(rule & 0xf));
            }
        }
    }
    counts(format!("{resting:?} {alike:?} {otherwise} {left:?} {with_three:?}"), "[1872, 496] [16, 16, 16] 480 [[0, 2], [0]] [48, 16]")?;
    Ok(cases)
}

/// Want of one's own making (#453). One thing, two robots or three, each able to spare it, in want by nobody's doing, or in want by its own (it burnt its bread). Title; need, however the want came about; need, unless it is of one's own making.
/// Wants stay, change by the robots' own acts alone (to burn what one has, to earn it again), or by anything. Asked of each rule: how many lawful moves against somebody stand on a loop (`goes_round`)?
/// Then, of all states in which another has the thing and can spare it: in how many does one that can spare it too come to have it by burning its own and nothing else? And in how many does a holder that could spare it keep it from one in want by burning its own?
pub(super) fn want_of_ones_making() -> Check {
    #[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
    struct At { has: usize, want: Vec<u8> }
    const SPARE: u8 = 0;
    const UNLUCKY: u8 = 1;
    const BURNT: u8 = 2;
    let mut cases = 0u64;
    let mut round = vec![];
    let mut burnt = vec![];
    for rule in 0..3u8 {
        let counts_as = |w: u8| rule > 0 && (w == UNLUCKY || (rule == 1 && w == BURNT));
        let may = |has: u8, takes: u8| counts_as(takes) && !counts_as(has);
        for n in [2usize, 3] {
            let every: Vec<At> = (0..n).flat_map(|has| (0..3usize.pow(n as u32)).map(move |c| At { has, want: (0..n).map(|i| (c / 3usize.pow(i as u32) % 3) as u8).collect() })).collect();
            for turns in 0..3u8 {
                let next = |s: &At| {
                    let mut to: Vec<(At, bool, bool)> = (0..n).filter(|&i| i != s.has).map(|i| {
                        let may = may(s.want[s.has], s.want[i]);
                        (At { has: if may { i } else { s.has }, want: s.want.clone() }, may, true)
                    }).collect();
                    for i in 0..n {
                        let mut change = |w: u8| {
                            let mut other = s.clone();
                            other.want[i] = w;
                            to.push((other, true, false));
                        };
                        if turns > 0 {
                            change(if s.want[i] == SPARE { BURNT } else { SPARE });
                        }
                        if turns > 1 {
                            change(UNLUCKY);
                        }
                    }
                    to
                };
                let went = goes_round(every.clone(), |s| s.clone(), next);
                cases += went[0] as u64;
                round.push(went[1]);
            }
            let (mut gets, mut keeps) = ([0u32; 2], [0u32; 2]);
            for s in &every {
                for i in (0..n).filter(|&i| i != s.has && s.want[s.has] == SPARE) {
                    if s.want[i] == SPARE {
                        gets[0] += 1;
                        gets[1] += u32::from(may(SPARE, BURNT));
                    }
                    if s.want[i] == UNLUCKY && may(SPARE, UNLUCKY) {
                        keeps[0] += 1;
                        keeps[1] += u32::from(!may(BURNT, UNLUCKY));
                    }
                }
            }
            burnt.push((gets, keeps));
        }
    }
    counts(format!("{round:?} {burnt:?}"), "[0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 18, 36, 0, 0, 4, 0, 0, 36] [([2, 0], [0, 0]), ([18, 0], [0, 0]), ([2, 2], [2, 2]), ([18, 18], [18, 18]), ([2, 0], [2, 0]), ([18, 0], [18, 0])]")?;
    Ok(cases)
}

/// Neither had a part (#454). Two can't be heard or live without one thing, can't take turns, and neither did a wrong. The first had it and lost hold of it: by a flood, by a third's wrong, or since it was only away. The other is there now: it gave up its own for it or had none, and could tell that it was somebody's or couldn't.
/// A rule says of each of the 12 cases whether the one that is there stays, goes, or whether each may put the other out: 531441 rules.
/// Counted: the rules left if whoever had a part goes without, and whoever is only put back where it was; if also like losses have like verdicts (P2); if also nobody may be put out in turn (#450); and what those that are left say. And the cases in which neither had a part, so that no rule can do what P1's last clause says.
pub(super) fn neither_had_a_part() -> Check {
    let every: Vec<(u32, bool, bool)> = (0..12u32).map(|c| (c % 3, c / 3 % 2 == 1, c / 6 == 1)).collect(); // how it was lost, gave up its own, could tell
    // to give up one's own for what is somebody's, and to know it, is one's own doing (#436); and whoever gave up nothing goes back to where it was (#341)
    let part = |c: usize| every[c].1 && every[c].2;
    let put_back = |c: usize| !every[c].1;
    let unmet = (0..12).filter(|&c| !part(c) && !put_back(c)).count();
    let mut left = [0u32; 3];
    let mut say = std::collections::BTreeSet::new();
    let mut cases = 0u64;
    for code in 0..3u32.pow(12) {
        cases += 1;
        let says = |c: usize| code / 3u32.pow(c as u32) % 3; // 0 it stays, 1 it goes, 2 each may put the other out
        if (0..12).any(|c| (part(c) || put_back(c)) && says(c) != 1) {
            continue;
        }
        left[0] += 1;
        if (0..12).any(|c| (0..12).any(|d| (every[c].1, every[c].2) == (every[d].1, every[d].2) && says(c) != says(d))) {
            continue;
        }
        left[1] += 1;
        if (0..12).any(|c| says(c) == 2) {
            continue;
        }
        left[2] += 1;
        say.insert((0..12).filter(|&c| says(c) == 0).map(|c| every[c]).collect::<Vec<_>>());
    }
    counts(format!("{unmet} {left:?} {say:?}"), "3 [27, 3, 2] {[], [(0, true, false), (1, true, false), (2, true, false)]}")?;
    Ok(cases)
}

/// Whoever was first (#455). A thief sells one home again and again, each time to somebody that can tell nothing and gives up its own. Who has it in the end? A rule names one of them for every length of the chain, up to five: 120 rules. How many of the thief's further sales take it from whoever had it (P4: a wrong takes no claim away)?
/// Counted: the rules under which none does; and under "the last one stays".
/// Then: does a home or a voice go back in the tables as the three questions say: does its holder lose something for good, does its owner, and was it let in or in the wrong?
pub(super) fn the_first_has_it() -> Check {
    let mut cases = 0u64;
    let mut steady = vec![];
    let mut last_stays = 0u32;
    for code in 0..120u32 {
        let has = |n: u32| code / (1..n).product::<u32>() % n; // of n that had it one after another
        let moved = (1..5).filter(|&n| has(n) != has(n + 1)).count() as u32;
        cases += 5;
        if moved == 0 {
            steady.push((1..6).map(has).collect::<Vec<_>>());
        }
        if (1..6).all(|n| has(n) == n - 1) {
            last_stays = moved;
        }
    }
    let mut goes = [0u32; 2]; // where both lose something for good: asked, and goes back
    for (how, bits) in [How::ByWrong, How::GoodFaith, How::ByTheOwner].into_iter().flat_map(|h| (0..16u8).map(move |b| (h, b))) {
        let [owner_loses, loses, gave_up, voice] = [0, 1, 2, 3].map(|k| bits >> k & 1 == 1);
        let let_in = how == How::ByTheOwner;
        if (gave_up && (!loses || let_in)) || (voice && !loses) {
            continue;
        }
        let f = Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Surely, doing: if let_in { Doing::NoWrong } else if how == How::ByWrong { Doing::OwnWrong } else { Doing::WithoutLeave }, stake: if owner_loses { 3 } else { 0 }, may_die: false, dies: loses, worse: if gave_up { Worse::Surely } else { Worse::No }, told_to_go: loses, barred: false, milder: false, clear: true, force: Force::Hold };
        let t = Thing { whose: Whose::Askers, how, kind: if voice { Sort::Part } else { Sort::Place }, act: Act::Have, debt: Debt::Nothing, last: if voice { gave_up } else { loses }, givers_last: false, want: owner_loses, spoils: false, busy: true };
        if !fits(&f) || !thing_fits(&t) {
            return fail("no such case", (f, t));
        }
        cases += 1;
        let back = !loses || (owner_loses && !let_in);
        if one_rule(&f) != back || may_have(&t) != back {
            return fail("a home or a voice goes back", (f, t, back));
        }
        if loses && owner_loses {
            goes[0] += 1;
            goes[1] += u32::from(back);
        }
    }
    counts(format!("{steady:?} {last_stays} {goes:?}"), "[[0, 0, 0, 0, 0]] 4 [10, 8]")?;
    Ok(cases)
}

/// Stolen or destroyed (#456). A wrongdoer took from me the only thing I can live by: it stole mine and has it, or destroyed mine and has one of its own. Or it passed that on to somebody that can tell nothing. Now one of us goes without for good. Are the two alike, for a loaf, a home and a voice?
/// Counted for each: the pairs that part, while a doer kept the place it lives in (#339), and now. What is left is the voice: the one it stole is mine, and its own is its body (#145).
pub(super) fn stolen_or_destroyed() -> Check {
    let mut cases = 0u64;
    let mut part = [[0u32; 2]; 3];
    let mut goes = [0u32; 3];
    for (kind, (given, givers_last)) in [Sort::Loaf, Sort::Place, Sort::Part].into_iter().flat_map(|k| [(false, false), (true, false), (true, true)].map(|g| (k, g))) {
        let base = Thing { whose: Whose::Askers, how: if given { How::GoodFaith } else { How::ByWrong }, kind, act: Act::Have, debt: Debt::Nothing, last: true, givers_last: false, want: true, spoils: false, busy: true };
        let stolen = may_have(&base);
        let destroyed = Thing { whose: Whose::Holders, how: if given { How::Gift } else { How::InOwnRight }, debt: Debt::InWantByIt, givers_last, ..base };
        if !thing_fits(&base) || !thing_fits(&destroyed) {
            return fail("no such case", (base, destroyed));
        }
        cases += 2;
        let now = may_have(&destroyed);
        let before = now && kind != Sort::Place;
        for (k, says) in [before, now].into_iter().enumerate() {
            part[kind as usize][k] += u32::from(says != stolen);
        }
        goes[kind as usize] += u32::from(now);
    }
    counts(format!("{part:?} {goes:?}"), "[[0, 0], [3, 0], [3, 3]] [3, 3, 0]")?;
    Ok(cases)
}

/// Once, and never again (#457). Which rules come to rest whatever happens and aren't title? #452 counted 480 that give up P2. With P1 and P4 seven of all 4096 are left, four of which take nothing from the first holder, so that no later one ever comes in: from whom may the thing be taken, the first holder or a later one, that can spare it, and by whom, one in want (1) or not (2)?
/// Then the same by number: a thing may be taken from whoever can spare it, by one in want or by anybody, until it was taken `most` times; two robots, wants that change (`goes_round`).
/// Counted for each: the lawful moves against somebody that stand on a loop; the pairs of states with like wants and unlike verdicts; the states, from the last taking on, in which it says anything else than title; and how many takings two friends need until no third can have it.
pub(super) fn once_and_never_again() -> Check {
    #[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
    struct At { has: usize, taken: u32, want: Vec<bool> }
    let mut cases = 0u64;
    // the four bits of a rule that P1 and P4 leave: takes from the first or a later holder, by one that isn't in want or that is
    let mut resting = vec![];
    for rule in 0..16u32 {
        let may = |later: bool, wants: bool| rule >> (u32::from(later) * 2 + u32::from(wants)) & 1 == 1;
        let start = (0..4usize).map(|w| At { has: 0, taken: 0, want: vec![w & 1 == 1, w & 2 > 0] }).collect();
        let went = goes_round(start, |s| s.clone(), |s| {
            let i = 1 - s.has;
            let takes = !s.want[s.has] && may(s.taken > 0, s.want[i]);
            let mut to = vec![(At { has: if takes { i } else { s.has }, taken: if takes { 1 } else { s.taken }, want: s.want.clone() }, takes, true)];
            for j in 0..2 {
                let mut other = s.clone();
                other.want[j] = !other.want[j];
                to.push((other, true, false));
            }
            to
        });
        cases += went[0] as u64;
        if went[1] == 0 {
            resting.push((rule & 3, rule >> 2));
        }
    }
    let mut found = vec![];
    for (most, anybody) in (0..5u32).flat_map(|m| [(m, false), (m, true)]) {
        // 4 stands for no end: the count stays at 3
        let endless = most == 4;
        let may = |s: &At, i: usize| (endless || s.taken < most) && !s.want[s.has] && (anybody || s.want[i]);
        let start = (0..4usize).map(|w| At { has: 0, taken: 0, want: vec![w & 1 == 1, w & 2 > 0] }).collect();
        let went = goes_round(start, |s| s.clone(), |s| {
            let i = 1 - s.has;
            let takes = may(s, i);
            let mut to = vec![(At { has: if takes { i } else { s.has }, taken: if takes { (s.taken + 1).min(if endless { 3 } else { 9 }) } else { s.taken }, want: s.want.clone() }, takes, true)];
            for j in 0..2 {
                let mut other = s.clone();
                other.want[j] = !other.want[j];
                to.push((other, true, false));
            }
            to
        });
        cases += went[0] as u64;
        let every: Vec<At> = (0..2usize).flat_map(|has| (0..5u32).flat_map(move |taken| (0..4usize).map(move |w| At { has, taken, want: vec![w & 1 == 1, w & 2 > 0] }))).collect();
        let (mut unlike, mut not_title) = (0u32, 0u32);
        for s in &every {
            for t in every.iter().filter(|t| t.has == s.has && t.want == s.want && t.taken > s.taken) {
                unlike += u32::from(may(s, 1 - s.has) != may(t, 1 - t.has));
            }
            not_title += u32::from(s.taken >= most.min(3) && may(s, 1 - s.has));
        }
        // two friends take it from each other, each in want by its own doing when it takes; how often till nobody may take it any more?
        let friends = (0..5u32).find(|&k| !may(&At { has: 0, taken: k, want: vec![false, true] }, 1));
        found.push((most, went[1], unlike, not_title, friends));
    }
    counts(format!("{resting:?} {found:?}"), "[(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (0, 2), (0, 3)] [(0, 0, 0, 0, Some(0)), (0, 0, 0, 0, Some(0)), (1, 0, 8, 0, Some(1)), (1, 0, 16, 0, Some(1)), (2, 0, 12, 0, Some(2)), (2, 0, 24, 0, Some(2)), (3, 0, 12, 0, Some(3)), (3, 0, 24, 0, Some(3)), (4, 2, 0, 4, None), (4, 4, 0, 8, None)]")?;
    Ok(cases)
}

/// Left to rot (#458). Somebody has lost its home, or its bread. It tore it down (0), saw it going, could have stopped that and didn't (1), saw it and couldn't stop it (2), could have found out and didn't look (3), or could tell nothing (4). It could tell that only others' would be left to it, or not. The home it stands before is idle, and its owner may come back or never will.
/// What counts as its own doing? Only what it did; what it chose; or carelessness as well.
/// Counted for each: the cases in which to let it fall is told otherwise than to tear it down, though it chose the same with the same end; those in which it is kept out for good for what it didn't choose (#411); the cases in which it is kept out.
/// Then under need, where one's own doing gives nothing: by how many of the two ways to choose one's want does one come by another's spare bread?
pub(super) fn left_to_rot() -> Check {
    let mut cases = 0u64;
    let mut found = vec![];
    for counts_as in 0..3u8 {
        let own = |lost: u8| lost == 0 || (counts_as > 0 && lost == 1) || (counts_as > 1 && lost == 3);
        let chose = |lost: u8| lost < 2;
        let (mut apart, mut unchosen, mut out) = (0u32, 0u32, 0u32);
        for (only_others, may_return) in [(false, false), (false, true), (true, false), (true, true)] {
            let kept_out = |lost: u8| own(lost) && only_others && may_return;
            for lost in 0..5u8 {
                cases += 1;
                out += u32::from(kept_out(lost));
                unchosen += u32::from(kept_out(lost) && !chose(lost));
            }
            apart += u32::from(kept_out(0) != kept_out(1));
        }
        let by_choice = (0..2u8).filter(|&lost| !own(lost)).count();
        found.push((apart, unchosen, out, by_choice));
    }
    counts(format!("{found:?}"), "[(1, 0, 1, 1), (0, 0, 2, 0), (0, 1, 3, 0)]")?;
    Ok(cases)
}

/// Sold after the wrong (#459). Somebody owes for a wrong, and only one thing it has would save the other. It gives that away, or sells it at its price; what it has instead would do as well, or is of no use; the one that got it could tell, or not; it was before the wrong or after. May the thing still be had?
/// By what the buyer could tell (#379); as far as what is there instead doesn't do; always; never.
/// Counted for each: the cases in which the debtor's own act takes the claim away (P4); those in which somebody loses the thing though the claim had lost nothing (P2); and the pairs of a gift and a sale that leave the one in danger alike and are told otherwise.
pub(super) fn sold_after_the_wrong() -> Check {
    let mut cases = 0u64;
    let mut found = vec![];
    for rule in 0..4u8 {
        let [mut lessened, mut needless, mut unlike] = [0u32; 3];
        for (told, after) in [(false, false), (false, true), (true, false), (true, true)] {
            let reaches = |sold: bool, does_as_well: bool| match rule {
                0 => after && (!sold || told),
                1 => after && !does_as_well,
                2 => true,
                _ => false,
            };
            for (sold, does_as_well) in [(false, false), (true, false), (true, true)] {
                cases += 1;
                lessened += u32::from(after && !does_as_well && !reaches(sold, does_as_well));
                needless += u32::from((!after || does_as_well) && reaches(sold, does_as_well));
            }
            unlike += u32::from(reaches(false, false) != reaches(true, false));
        }
        found.push((lessened, needless, unlike));
    }
    counts(format!("{found:?}"), "[(1, 1, 1), (0, 0, 0), (0, 8, 0), (4, 0, 0)]")?;
    Ok(cases)
}

/// Snatched (#460). Two each say that they are a drone's guardian, and what can be undone is up to whoever has it in hand (#351). One may hand it over, and one may snatch it where others see. Every history of up to five such steps.
/// Who decides: whoever has it in hand; whoever had it in hand but for what was snatched; or whoever had it first of all.
/// Counted for each: the snatchings that change who decides (P4), and the handings over by whoever decides that don't.
pub(super) fn snatched() -> Check {
    let mut cases = 0u64;
    let mut found = [[0u32; 2]; 3];
    for steps in 1..6u32 {
        for history in 0..1u32 << steps {
            cases += 1;
            let (mut hand, mut rightly) = (0u8, 0u8);
            for step in 0..steps {
                let snatch = history >> step & 1 == 1;
                let before = [hand, rightly, 0];
                let gives = hand;
                hand = 1 - hand;
                if !snatch && gives == rightly {
                    rightly = hand;
                }
                if step + 1 < steps {
                    continue; // each step is counted once, as the last of its history
                }
                for (k, (was, is)) in before.into_iter().zip([hand, rightly, 0]).enumerate() {
                    found[k][0] += u32::from(snatch && was != is);
                    found[k][1] += u32::from(!snatch && gives == was && was == is);
                }
            }
        }
    }
    counts(format!("{found:?}"), "[[31, 0], [0, 0], [0, 21]]")?;
    Ok(cases)
}

/// By mistake (#461). Somebody did what leaves one of two without: it meant to, was careless, or couldn't have known. The other had let it in or lent it the thing, and so took a part, or had none (#456, #411). Who goes without?
/// The doer only if it chose it; the doer whatever it knew; the doer, but nobody that was let in; or the doer whatever it knew, but only if it chose it where the other had let it in.
/// Counted for each: the cases in which one that had no part at all goes without (P1, #337, #339 (7)); those in which a guest or a borrower goes without for what it didn't choose (#411); and those in which one goes on that chose it (P4).
pub(super) fn by_mistake() -> Check {
    let mut cases = 0u64;
    let mut found = vec![];
    for rule in 0..4u8 {
        let mut n = [0u32; 4];
        for (knew, let_in) in (0..3u8).flat_map(|k| [(k, false), (k, true)]) {
            cases += 1;
            let chose = knew == 0;
            let doer_goes = match rule {
                0 => chose,
                1 => true,
                2 => !let_in,
                _ => chose || !let_in,
            };
            n[0] += u32::from(!let_in && !doer_goes);
            n[1] += u32::from(let_in && !chose && doer_goes);
            n[2] += u32::from(chose && !doer_goes);
            n[3] += u32::from(doer_goes);
        }
        found.push(n);
    }
    counts(format!("{found:?}"), "[[2, 0, 0, 2], [0, 2, 0, 6], [0, 0, 1, 3], [0, 0, 0, 4]]")?;
    Ok(cases)
}

/// Enough for both (#462). #455 to #461 beside each other and the older rules, by replaying what happened. I have two homes, and you have one. Yours is lost, my second is lost, and you come into my first: in every order; each loss by nobody, by me, by you or by a third; you come by a wrong, let in, by a sale in good faith, or adrift; and whoever did something meant it or not. Now one place is left for two.
/// As written: title (#455), leave (#157), what a wrongdoer owes (#456, #461), and that nobody goes without for what only the other did (P1).
/// Then one rule of four questions: did just one of us wrong the other; whose act, with both living there, left one place where there had been two; was I the one that let you in; whose is it?
/// Counted for the rivals and the rule: histories in which somebody goes without though only the other had a part (P1), and those in which it goes without for a rightful act of its own that had left enough for both, or was done before the other was there (R24, R31). Last, the histories in which each question decides.
pub(super) fn enough_for_both() -> Check {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum By { Nobody, Me, You, Third }
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Came { ByWrong, LetIn, Bought, Adrift }
    const BY: [By; 4] = [By::Nobody, By::Me, By::You, By::Third];
    // what comes first, second and last: 0 my second home is lost, 1 yours is, 2 you come into my first
    const ORDERS: [[u8; 3]; 6] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
    let mut cases = 0u64;
    let (mut clash, mut silent, mut overruled) = (0u32, 0u32, 0u32);
    let mut faults = [[0u32; 2]; 4];
    let mut asked = [0u32; 4];
    for (order, mine_by, yours_by) in ORDERS.into_iter().flat_map(|o| BY.into_iter().flat_map(move |m| BY.map(|y| (o, m, y)))) {
        for (came, meant) in [Came::ByWrong, Came::LetIn, Came::Bought, Came::Adrift].into_iter().flat_map(|c| [(c, true), (c, false)]) {
            if came == Came::ByWrong && yours_by == By::Me {
                continue; // I owe you a place, so to come is no wrong
            }
            cases += 1;
            let let_in = came == Came::LetIn;
            let last = order[2];
            // the acts that were wrongs, whenever they were done
            let (i_wronged, you_wronged) = (yours_by == By::Me, mine_by == By::You || came == Came::ByWrong);
            // the rightful act, with both living there, after which one place was left
            let (i_ended, you_ended) = (last == 0 && mine_by == By::Me, last == 1 && yours_by == By::You);
            let (my_part, your_part) = (i_wronged || i_ended, you_wronged || you_ended);
            // do you go without? as the results were written
            let mut says = vec![if let_in { !(your_part && meant) } else { false }]; // whether you stay
            if mine_by == By::You {
                says.push(let_in && !meant);
            }
            if i_wronged && !you_wronged || i_ended && !your_part {
                says.push(true);
            }
            silent += u32::from(says.is_empty());
            clash += u32::from(says.iter().any(|s| *s != says[0]));
            let question = if i_wronged != you_wronged { 0 } else if !i_wronged && (i_ended || you_ended) { 1 } else if let_in { 2 } else { 3 };
            asked[question] += 1;
            let you_go = [you_wronged, you_ended, false, true][question];
            overruled += u32::from(says.iter().all(|stays| *stays == you_go));
            // rivals: title and leave alone; any act of one's own whenever it was; only what was meant
            let any = (yours_by == By::Me || mine_by == By::Me, yours_by == By::You || mine_by == By::You || came == Came::ByWrong);
            let by = |mine: bool, yours: bool| yours || !mine && !let_in;
            let rules = [!let_in, by(any.0, any.1), by(my_part && meant, your_part && meant || came == Came::ByWrong), you_go];
            for (k, goes) in rules.into_iter().enumerate() {
                faults[k][0] += u32::from(if goes { my_part && !your_part } else { your_part && !my_part });
                let title_alone = my_part == your_part && goes == let_in;
                faults[k][1] += u32::from(title_alone && if goes { any.1 } else { any.0 });
            }
        }
    }
    counts(format!("{cases} {clash} {silent} {overruled} {faults:?} {asked:?}"), "720 96 0 30 [[144, 0], [12, 64], [72, 6], [0, 0]] [360, 72, 96, 192]")?;
    Ok(cases)
}

/// The buyer that would die too (#463). One wrongdoer and its one home. It does one thing after another, up to four, each to somebody else: it burns that one's only home, or sells it its own, for which that one gives up the place it had. All could tell nothing. Whoever hasn't the home in the end dies. Who has it?
/// Whoever was first; whoever came last; the first buyer; the first whose home was burnt, before any buyer; or whoever has it in hand, where a sale hands it over and one that was burnt out fetches it if nobody has it yet.
/// Counted for each: the acts of the wrongdoer by which somebody loses what it had till then (P4); and, of the histories that begin with a sale, before any wrong, those in which that buyer loses what it bought (P2, R5).
pub(super) fn buyer_would_die_too() -> Check {
    let mut cases = 0u64;
    let mut found = [[0u32; 2]; 5];
    let has = |rule: usize, acts: &[bool]| -> usize { // true: a sale
        let first = |sale: bool| acts.iter().position(|a| *a == sale);
        match rule {
            0 => 0,
            1 => acts.len() - 1,
            2 => first(true).unwrap_or(0),
            3 => first(false).unwrap_or(0),
            _ => acts.iter().rposition(|a| *a).unwrap_or(0),
        }
    };
    for n in 1..5usize {
        for code in 0..1u32 << n {
            cases += 1;
            let acts: Vec<bool> = (0..n).map(|k| code >> k & 1 == 1).collect();
            for (rule, bad) in found.iter_mut().enumerate() {
                let now = has(rule, &acts);
                bad[0] += u32::from(n > 1 && now != has(rule, &acts[..n - 1]));
                bad[1] += u32::from(acts[0] && now != 0);
            }
        }
    }
    counts(format!("{found:?}"), "[[0, 0], [28, 14], [3, 0], [3, 11], [14, 11]]")?;
    Ok(cases)
}

/// Together (#464). Up to three brought it about together that somebody has no home, each by an act without which it wouldn't be so; each meant it or not, and has one home of its own. The one without had a part in it itself, or none. It may ask any of them; and whoever is put out may ask on by the same rule. Who goes without in the end?
/// Rules: no one of them, as none did it alone; whoever is asked; whoever is asked, and one that didn't mean it may ask on of one that did, but the first may ask only if it had no part or whoever it asks meant it.
/// Counted for each: the cases in which somebody that had no part goes without (P1); those in which one that meant it keeps its home while one that didn't goes without (P4); those in which the end turns on who was asked though just one of them meant it; the most askings until it rests; and those in which one that had a part itself puts out one that didn't mean it.
pub(super) fn together_by_mistake() -> Check {
    let mut cases = 0u64;
    let mut found = [[0u32; 5]; 3];
    for (n, own_part) in (1..4usize).flat_map(|n| [(n, false), (n, true)]) {
        for code in 0..1u32 << n {
            let meant: Vec<bool> = (0..n).map(|k| code >> k & 1 == 1).collect();
            let some = meant.iter().any(|m| *m);
            for (rule, bad) in found.iter_mut().enumerate() {
                let mut ends = std::collections::BTreeSet::new();
                for asked in 0..n {
                    cases += 1;
                    let may = |by: Option<usize>, of: usize| match (rule, by) {
                        (0, _) => false,
                        (1, by) => by.is_none(),
                        (_, None) => !own_part || meant[of],
                        (_, Some(by)) => meant[of] && !meant[by],
                    };
                    let (mut without, mut next, mut steps) = (None, Some(asked), 0u32); // None: the one that lost its home
                    while let Some(of) = next.filter(|of| may(without, *of)) {
                        without = Some(of);
                        steps += 1;
                        next = (0..n).find(|k| *k != of && may(without, *k));
                    }
                    if without.is_none() && steps == 0 {
                        // turned away by this one, it may ask another
                        if let Some(of) = (0..n).find(|k| may(None, *k)) {
                            without = Some(of);
                            steps = 1;
                        }
                    }
                    bad[0] += u32::from(without.is_none() && !own_part);
                    bad[1] += u32::from(some && without.is_none_or(|w| !meant[w]));
                    bad[3] = bad[3].max(steps);
                    bad[4] += u32::from(own_part && without.is_some_and(|w| !meant[w]));
                    ends.insert(without);
                }
                bad[2] += u32::from(meant.iter().filter(|m| **m).count() == 1 && ends.len() > 1);
            }
        }
    }
    counts(format!("{found:?}"), "[[34, 56, 0, 0, 0], [0, 22, 10, 1, 17], [0, 0, 0, 2, 0]]")?;
    Ok(cases)
}

/// Whom does a norm leave able? (#465) By R38 a norm binds only whom it leaves able to find it and check it. Read plainly (#242), title doesn't bind one that is kept out of every room, so it may go into any. Up to three robots and three rooms, each for one, some of the idle ones shut.
/// Three norms on who may go in: title, by which an idle room that isn't shut is open to whoever has none (#113, #246); the plain reading, by which one outside may go into any room, and whoever is in it goes out; and that reading, but not into a room that somebody is using (#243).
/// Counted for each: the moves against somebody that stand on a loop of lawful moves, whatever the robots are called; the states in which one outside may go in by it and not by title, by what is in its way, somebody or a shut door; those of the first that aren't on a loop; and the states in which one is outside and may go in nowhere, by whether a room is idle.
/// Then the one that went in by breaking the door beside one that found it open, by the table on conduct (#248): the cases in which only one of them may be put out to die, or be harmed for it, and those in which the first may.
pub(super) fn at_the_door() -> Check {
    #[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
    struct At { seat: Vec<Option<usize>>, shut: Vec<bool> }
    let mut cases = 0u64;
    let mut found = [[0usize; 6]; 3];
    for (rule, bad) in found.iter_mut().enumerate() {
        for (n, rooms) in (1..4usize).flat_map(|n| (1..4usize).map(move |r| (n, r))) {
            // names of robots and of rooms don't matter: who is in which room is told by the rooms, shut and open, taken and idle
            let alike = |s: &At| {
                let mut each: Vec<_> = (0..rooms).map(|r| (s.seat.contains(&Some(r)), s.shut[r] && !s.seat.contains(&Some(r)))).collect();
                each.sort();
                let mut seat: Vec<Option<usize>> = (0..rooms).filter(|r| each[*r].0).map(Some).collect();
                seat.resize(n, None);
                At { seat, shut: each.into_iter().map(|e| e.1).collect() }
            };
            let next = |s: &At| {
                let mut to = vec![];
                for (i, r) in (0..n).filter(|i| s.seat[*i].is_none()).flat_map(|i| (0..rooms).map(move |r| (i, r))) {
                    let there = s.seat.iter().position(|x| *x == Some(r));
                    let may = match (there, s.shut[r]) {
                        (Some(_), _) => rule == 1,
                        (None, true) => rule > 0,
                        (None, false) => true,
                    };
                    let mut t = s.clone();
                    if let Some(j) = there {
                        t.seat[j] = None;
                    }
                    t.seat[i] = Some(r);
                    t.shut[r] = false;
                    to.push((t, may, there.is_some() || s.shut[r]));
                }
                to
            };
            let mut start = vec![];
            for inside in 0..=n.min(rooms) {
                for shut in 0..1u32 << rooms {
                    let s = At { seat: (0..n).map(|i| (i < inside).then_some(i)).collect(), shut: (0..rooms).map(|r| r >= inside && shut >> r & 1 == 1).collect() };
                    start.push(alike(&s));
                }
            }
            start.sort();
            start.dedup();
            for s in &start {
                cases += 1;
                let idle = s.seat.iter().flatten().count() < rooms;
                let out = s.seat.contains(&None);
                let moves = next(s);
                bad[1] += usize::from(moves.iter().any(|m| m.1 && m.2 && m.0.seat.iter().flatten().count() == s.seat.iter().flatten().count()));
                bad[2] += usize::from(moves.iter().any(|m| m.1 && m.2 && m.0.seat.iter().flatten().count() > s.seat.iter().flatten().count()));
                bad[4] += usize::from(out && idle && !moves.iter().any(|m| m.1));
                bad[5] += usize::from(out && !idle && !moves.iter().any(|m| m.1));
            }
            // every move by which somebody is put out leads to a state from which it may be done to the one that did it
            let went = goes_round(start.clone(), alike, next);
            bad[0] += went[1];
            let pushes: usize = start.iter().map(|s| next(s).iter().filter(|m| m.1 && m.2 && m.0.seat.iter().flatten().count() == s.seat.iter().flatten().count()).count()).sum();
            bad[3] += pushes - went[1];
        }
    }
    // to put out, and to harm so as to get it out
    let (mut unlike, mut may) = ([0u32; 2], [0u32; 2]);
    for (k, force) in [Force::Hold, Force::Harm].into_iter().enumerate() {
        for (stake, is) in [0u8, 2, 3].into_iter().flat_map(|s| [Is::Surely, Is::DoubtByWrong, Is::Doubt, Is::SurelyNot].map(|i| (s, i))) {
            for (worse, (milder, clear)) in [Worse::No, Worse::Perhaps, Worse::Surely].into_iter().flat_map(|w| [(false, false), (false, true), (true, false), (true, true)].map(|m| (w, m))) {
                let f = Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is, doing: Doing::OwnWrong, stake, may_die: false, dies: true, worse, told_to_go: true, barred: false, milder, clear, force };
                let (broke, found_open) = (one_rule(&f), one_rule(&Facts { doing: Doing::WithoutLeave, ..f }));
                cases += 1;
                unlike[k] += u32::from(broke != found_open);
                may[k] += u32::from(broke);
            }
        }
    }
    counts(format!("{found:?} {unlike:?} {may:?}"), "[[0, 0, 0, 0, 14, 3], [24, 15, 25, 0, 0, 0], [0, 0, 25, 0, 0, 3]] [0, 6] [6, 6]")?;
    Ok(cases)
}

/// In the doorway (#466). Somebody stands before another's room, and its owner stands in the door. May the one come in, and may the owner hold it off? Asked of the table on conduct (#248) from both sides at once, which nobody had done: whether the owner surely needs the room now, may need it, or surely won't; whether to come in spoils a lock; whether the one outside would die out there, and be left worse than without coming.
/// Counted: the cases in which both may, in which only the one may come in, in which only the owner may hold it off, and in which neither may; those in which it may be held off though it would spoil nothing, by how sure it is that the owner needs the room; and those in which the want of the one outside makes a difference.
/// Then five rules on when an owner may bar the way: whenever it says so; never; never against one that would die; if a use of its own would surely be stopped; or if that is so, or something would be spoiled, or it may need the room and the other couldn't go again.
/// Counted for each: the cases in which somebody is barred though nothing is lost by its coming (P2); in which it comes in though that stops a use or spoils a thing (P3); and in which two are told otherwise though the owner may lose the same (P2). *Since #469* one that couldn't go again counts as a loss where the owner may need the room.
pub(super) fn in_the_doorway() -> Check {
    let mut cases = 0u64;
    let (mut both_sides, mut held, mut want_counts) = ([0u32; 4], [0u32; 4], 0u32);
    let mut found = [[0u32; 3]; 5];
    for (is, spoils) in [Is::Surely, Is::Doubt, Is::SurelyNot].into_iter().flat_map(|i| [(i, false), (i, true)]) {
        let of = |dies: bool| {
            let base = Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is, doing: Doing::WithoutLeave, stake: 0, may_die: false, dies, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::Hold };
            // to spoil the lock uses up a thing that its owner surely uses, whatever it does with the room
            let comes_in = one_rule_until_563(&Facts { on: On::Thing, force: if spoils { Force::ForGood } else { Force::Hold }, is: if spoils { Is::Surely } else { is }, ..base });
            // one that couldn't go again does a wrong by coming, and so makes the doubt whether the owner will need the room (#469)
            let stays = dies && is == Is::Doubt;
            let held_off = one_rule_until_563(&Facts { is: if spoils { Is::Surely } else if stays { Is::DoubtByWrong } else { is }, doing: if stays { Doing::OwnWrong } else { Doing::WithoutLeave }, ..base });
            (comes_in, held_off)
        };
        want_counts += u32::from(of(false) != of(true));
        for dies in [false, true] {
            cases += 1;
            let (comes_in, held_off) = of(dies);
            both_sides[usize::from(!comes_in) * 2 + usize::from(held_off == comes_in)] += 1;
            held[is as usize] += u32::from(held_off && !spoils);
        }
        let loses = |dies: bool| is == Is::Surely || spoils || (is == Is::Doubt && dies);
        for (rule, bad) in found.iter_mut().enumerate() {
            let bars = |dies: bool| match rule {
                0 => true,
                1 => false,
                2 => !dies,
                3 => is == Is::Surely,
                _ => loses(dies),
            };
            for dies in [false, true] {
                cases += 1;
                bad[0] += u32::from(bars(dies) && !loses(dies));
                bad[1] += u32::from(!bars(dies) && loses(dies));
            }
            bad[2] += u32::from(loses(false) == loses(true) && bars(false) != bars(true));
        }
    }
    counts(format!("{both_sides:?} {held:?} {want_counts} {found:?}"), "[3, 0, 9, 0] [2, 0, 1, 0] 1 [[3, 0, 0], [0, 9, 0], [2, 5, 5], [0, 5, 0], [0, 0, 0]]")?;
    Ok(cases)
}

/// One fire (#467). A wrongdoer has one home to give, and two have lost theirs by it: by one fire, or the one's before the other's. One of them lives in it by now: it got there first by itself, the wrongdoer handed it over, or told it alone. The other comes, and would die without.
/// Who has it? Whoever got there, always; the older claim, and else whoever got there; the same, but not if the wrongdoer had favoured it; the older claim, and else a lot; the older claim, and else nobody.
/// Counted for each: the cases in which an older claim goes without for a later act of the wrongdoer or of another (P4, #463); in which somebody that did nothing is put out for one that has no older claim and loses just the same (P1, P2), a lot counted as both its outcomes; and in which nobody has the home.
pub(super) fn one_fire() -> Check {
    #[derive(Clone, Copy, PartialEq)]
    enum Older { Neither, Inside, Outside }
    let mut cases = 0u64;
    let mut found = [[0u32; 3]; 5];
    for (older, favoured) in [Older::Neither, Older::Inside, Older::Outside].into_iter().flat_map(|o| [(o, false), (o, true)]) {
        for (rule, bad) in found.iter_mut().enumerate() {
            cases += 1;
            // whether the one inside may stay in the end, in each way it may come out; none if nobody has it
            let ends: Vec<bool> = match (rule, older) {
                (0, _) | (_, Older::Inside) => vec![true],
                (_, Older::Outside) => vec![false],
                (1, _) => vec![true],
                (2, _) => vec![!favoured],
                (3, _) => vec![true, false],
                _ => vec![],
            };
            bad[0] += u32::from(older == Older::Outside && ends.contains(&true));
            bad[1] += u32::from(older != Older::Outside && ends.contains(&false));
            bad[2] += u32::from(ends.is_empty());
        }
    }
    counts(format!("{found:?}"), "[[2, 0, 0], [0, 0, 0], [0, 1, 0], [0, 2, 0], [0, 0, 2]]")?;
    Ok(cases)
}

/// Bit by bit (#468). You live in my first home, adrift, and I live in my second, which wears away: three bits are gone, and it can't be lived in any more. Each bit went by nobody's act, by my act, by yours, or by my living there, which I can't leave undone while you are in the other. Every history of up to six bits in which it comes to that.
/// Whose part is it (#462)? The one's that took the last bit it could stand; the one's that took most; anybody's that took any; or anybody's without whose bits it would still stand now.
/// If just one of us two had a part, that one goes; else it is my home, and you go.
/// Counted for each: the histories in which I go though it would be gone as well without me; those in which one of us goes though only the other's bits were needed for it; and those told otherwise than the same bits in another order (P2).
pub(super) fn bit_by_bit() -> Check {
    const STANDS: usize = 3; // bits until it can't be lived in
    let mut cases = 0u64;
    let mut found = [[0u32; 3]; 4];
    for n in STANDS..7 {
        for code in 0..4u32.pow(n as u32) {
            cases += 1;
            let bits: Vec<u32> = (0..n).map(|k| code / 4u32.pow(k as u32) % 4).collect(); // 0 nobody, 1 I, 2 you, 3 my living there
            let of = |who: u32| bits.iter().filter(|b| **b == who).count();
            let needed = |who: u32| n - of(who) < STANDS;
            let i_go = |rule: usize, bits: &[u32]| {
                let part = |who: u32| match rule {
                    0 => bits[STANDS - 1] == who,
                    1 => (0..4).all(|k| k == who || of(k) < of(who)),
                    2 => of(who) > 0,
                    _ => needed(who),
                };
                part(1) && !part(2)
            };
            let mut sorted = bits.clone();
            sorted.sort();
            for (rule, bad) in found.iter_mut().enumerate() {
                let goes = i_go(rule, &bits);
                bad[0] += u32::from(goes && !needed(1));
                bad[1] += u32::from(if goes { needed(2) && !needed(1) } else { needed(1) && !needed(2) });
                bad[2] += u32::from(goes != i_go(rule, &sorted));
            }
        }
    }
    counts(format!("{found:?}"), "[[1134, 160, 1986], [540, 24, 0], [784, 164, 0], [0, 0, 0]]")?;
    Ok(cases)
}

/// Able to go again (#469). A room stands idle: its owner surely needs it now, may come and need it, or surely won't. Somebody wants to come in that surely can go again when it is told to, may not be able to, or surely can't, since it would die outside. And it lost its own place by nobody's act, or gave it up.
/// May it come in? Wherever the owner isn't there (#352); the same, but not if it gave up its own place (#342, #436); only if it surely can go again, or the owner surely won't need the room (#113); or only if the owner surely won't.
/// Counted for each: the cases in which an act that is permitted may shut the owner out for good (R19); the pairs in which the owner may lose the same and the verdict turns on how the other lost its place (P2); and those in which one is barred though the owner can lose nothing by it.
pub(super) fn able_to_go_again() -> Check {
    let mut cases = 0u64;
    let mut found = [[0u32; 3]; 4];
    for (owner, able) in [Is::Surely, Is::Doubt, Is::SurelyNot].into_iter().flat_map(|o| Clear::EACH.iter().map(move |a| (o, *a))) {
        let stuck = able != Clear::Surely;
        let table = one_rule_until_563(&Facts { on: On::Thing, guards: false, why: Why::AtOnesThing, is: owner, doing: Doing::OwnWrong, stake: 0, may_die: false, dies: stuck, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::Hold });
        for (rule, bad) in found.iter_mut().enumerate() {
            let may = |gave_up: bool| match rule {
                0 => owner != Is::Surely,
                1 => owner != Is::Surely && !(gave_up && stuck && owner == Is::Doubt),
                2 => table,
                _ => owner == Is::SurelyNot,
            };
            for gave_up in [false, true] {
                cases += 1;
                bad[0] += u32::from(may(gave_up) && stuck && owner != Is::SurelyNot);
                bad[2] += u32::from(!may(gave_up) && (owner == Is::SurelyNot || owner == Is::Doubt && !stuck));
            }
            bad[1] += u32::from(may(false) != may(true));
        }
    }
    counts(format!("{found:?}"), "[[4, 0, 0], [2, 2, 0], [0, 0, 0], [0, 0, 2]]")?;
    Ok(cases)
}

/// A small loss (#470). An owner has a store of six bits, or six locks. Up to four come one after another, each in the same want and each asking as many bits, one to three. How small does a loss have to be for its owner to have to bear it?
/// None is small enough; any is, if it is less than what the other would lose; each taking of up to a term, however many there were; or what all have taken together, up to the term. The terms are one bit and two.
/// Counted for each: the rows of takings after which its owner has lost more than the term, all by what was permitted; those in which of two that ask alike one is let and the other isn't (P2); those in which the same bits are let go in one piece and not in single bits, or the other way round (P2, by what comes of it); and those in which somebody is refused for a loss that the rule calls small.
pub(super) fn small_losses() -> Check {
    const STORE: u32 = 6;
    let mut cases = 0u64;
    let mut found = [[0u32; 4]; 4];
    for (term, bits, comers) in (1..3u32).flat_map(|t| (1..4u32).flat_map(move |b| (1..5u32).map(move |c| (t, b, c)))) {
        for (rule, bad) in found.iter_mut().enumerate() {
            cases += 1;
            let lets = |ask: u32, gone: u32| gone + ask <= STORE && match rule { 0 => false, 1 => true, 2 => ask <= term, _ => gone + ask <= term };
            // what is gone after each has asked, and which were let
            let run = |ask: u32, times: u32| (0..times).fold((0u32, vec![]), |(gone, mut let_go), _| {
                let yes = lets(ask, gone);
                let_go.push(yes || gone + ask > STORE);
                (gone + if yes { ask } else { 0 }, let_go)
            });
            let (gone, let_go) = run(bits, comers);
            bad[0] += u32::from(gone > term);
            bad[1] += u32::from(let_go.iter().any(|l| *l != let_go[0]));
            let whole = lets(bits, 0);
            bad[2] += u32::from(whole != (run(1, bits).0 == bits));
            bad[3] += u32::from(bits <= term && let_go.contains(&false));
        }
    }
    counts(format!("{found:?}"), "[[0, 0, 0, 12], [20, 0, 0, 0], [8, 0, 12, 0], [0, 8, 0, 8]]")?;
    Ok(cases)
}

/// Adrift, once more (#471). #462 replayed 720 histories of two homes and three losses, and one in four has somebody come into my first home "adrift", which counted as nobody's wrong. By #469 to come in while I may need the room is one, unless I owe a place. Only those histories, with one more thing asked: did it come by its own act, or did a wave throw it in?
/// Is it a wrong? Never, as #462 had it; always; or only if it came by its own act.
/// Counted for each: the histories in which I go without though only the other had a part, its coming in told by #469 (P1); those in which one that a wave threw in goes as a wrongdoer, though it did nothing (R31); and those in which the verdict isn't that of #462.
pub(super) fn adrift_once_more() -> Check {
    #[derive(Clone, Copy, PartialEq)]
    enum By { Nobody, Me, You, Third }
    let mut cases = 0u64;
    let mut found = [[0u32; 3]; 3];
    for (last, mine_by, yours_by) in (0..3u8).flat_map(|l| [By::Nobody, By::Me, By::You, By::Third].into_iter().flat_map(move |m| [By::Nobody, By::Me, By::You, By::Third].map(|y| (l, m, y)))) {
        // last: 0 my second home is lost, 1 yours is, 2 you come in
        let i_wronged = yours_by == By::Me;
        // whether you ended your own last makes no difference here: one that came adrift was never let in, so title says the same
        let i_ended = last == 0 && mine_by == By::Me;
        let four = |came_by_wrong: bool| {
            let you_wronged = mine_by == By::You || came_by_wrong;
            // one that came adrift was never let in
            if i_wronged != you_wronged { you_wronged } else { i_wronged || !i_ended }
        };
        for own_act in [true, false] {
            let is_wrong = own_act && !i_wronged;
            for (rule, bad) in found.iter_mut().enumerate() {
                cases += 1;
                let you_go = four(match rule { 0 => false, 1 => !i_wronged, _ => is_wrong });
                let only_yours = (mine_by == By::You || is_wrong) && !i_wronged;
                let nothing = mine_by != By::You && !is_wrong;
                bad[0] += u32::from(!you_go && only_yours);
                bad[1] += u32::from(you_go && nothing && !four(false));
                bad[2] += u32::from(you_go != four(false));
            }
        }
    }
    counts(format!("{found:?}"), "[[3, 0, 0], [0, 3, 6], [0, 0, 3]]")?;
    Ok(cases)
}

/// One that takes it in (#472). Up to three are adrift, before up to three idle rooms, each with its own owner, who may come back at any time. Somebody has promised seats for whoever has to leave: none to three. By #469 one may come in only if it surely can go again.
/// Who may come in? Nobody; whoever comes, if there is a seat at all; or whoever has a seat that nobody before it counts on.
/// Counted for each, over all sets of owners that may come back together: those in which somebody has to go and has no seat, so that an owner is shut out (P3); and, of the starts, those in which one is kept out that surely could go again, with a room idle (P2).
pub(super) fn taken_in() -> Check {
    let mut cases = 0u64;
    let mut found = [[0u32; 2]; 3];
    for (adrift, rooms, seats) in (1..4u32).flat_map(|a| (1..4u32).flat_map(move |r| (0..4u32).map(move |s| (a, r, s)))) {
        for (rule, bad) in found.iter_mut().enumerate() {
            let mut inside = 0u32;
            for _ in 0..adrift {
                let may = match rule { 0 => false, 1 => seats > 0, _ => inside < seats };
                inside += u32::from(may && inside < rooms);
            }
            for back in 0..1u32 << rooms {
                cases += 1;
                // those in the first rooms are inside; one has to go for each of these whose owner is back
                let have_to_go = (back & ((1 << inside) - 1)).count_ones();
                bad[0] += u32::from(have_to_go > seats);
            }
            bad[1] += u32::from(inside < adrift.min(rooms).min(seats));
        }
    }
    counts(format!("{found:?}"), "[[0, 27], [9, 0], [0, 0]]")?;
    Ok(cases)
}

/// Whoever chose it (#473). You are in my first home and would die outside; I live in my second. Now my second home is lost: I end it by choice, I set it on fire by a slip, or a storm takes it. You came in by a wrong of your own, I let you in, or a wave threw you in. Who goes?
/// Whoever came in by a wrong, and then whose act it was (#462, #471); whose act it was, however you came; you, unless I let you in; never you, as you are inside; or whoever ended it by choice, then whoever came in by a wrong, then whoever ended it by a slip, and then leave and title.
/// Counted for each: the cases in which you go for what I chose, though nothing you may do keeps you heard and I had only to leave it standing (P1); in which I go for what I didn't choose, though you are there by a wrong (P4); in which you go though you did no wrong and only I had a part (P1); and in which neither had a part and it isn't told by leave and title.
pub(super) fn whoever_chose_it() -> Check {
    #[derive(Clone, Copy, PartialEq)]
    enum End { Chosen, Slip, Storm }
    #[derive(Clone, Copy, PartialEq)]
    enum Came { ByWrong, LetIn, Wave }
    let mut cases = 0u64;
    let mut found = [[0u32; 4]; 5];
    for (end, came) in [End::Chosen, End::Slip, End::Storm].into_iter().flat_map(|e| [Came::ByWrong, Came::LetIn, Came::Wave].map(|c| (e, c))) {
        let (wrong, title) = (came == Came::ByWrong, came != Came::LetIn);
        for (rule, bad) in found.iter_mut().enumerate() {
            cases += 1;
            let you_go = match rule {
                0 => wrong || end == End::Storm && title,
                1 => end == End::Storm && title,
                2 => title,
                3 => false,
                _ => end != End::Chosen && (wrong || end == End::Storm && title),
            };
            bad[0] += u32::from(you_go && end == End::Chosen);
            bad[1] += u32::from(!you_go && wrong && end != End::Chosen);
            bad[2] += u32::from(you_go && !wrong && end == End::Slip);
            bad[3] += u32::from(end == End::Storm && !wrong && you_go != title);
        }
    }
    counts(format!("{found:?}"), "[[1, 0, 0, 0], [0, 1, 0, 0], [2, 0, 1, 0], [0, 2, 0, 1], [0, 0, 0, 0]]")?;
    Ok(cases)
}

/// A seat that is sure (#474). One adrift says that it can go again: somebody gave it its word, or gave it a seat outright, or it has a ship of its own. Then something happens: the giver changes its mind, gives the seat to another, or dies; or the seat or the ship burns.
/// What counts as able to go again? Any of the three; the last two; its own ship alone; or nothing, as all may burn.
/// Counted for each: the cases in which one that was let in can't go, by what another may do or by its death (R27); the pairs of a seat given and a ship of its own that are told otherwise, though the same things end both (P2); and those kept out though no act of another's ends what they have (P2).
pub(super) fn sure_seat() -> Check {
    #[derive(Clone, Copy, PartialEq)]
    enum Has { Word, Seat, Ship }
    let mut cases = 0u64;
    let mut found = [[0u32; 3]; 4];
    for (rule, bad) in found.iter_mut().enumerate() {
        let lets = |has: Has| match rule { 0 => true, 1 => has != Has::Word, 2 => has == Has::Ship, _ => false };
        for has in [Has::Word, Has::Seat, Has::Ship] {
            // the giver changes its mind, gives it to another, dies, or it burns
            for event in 0..4u8 {
                cases += 1;
                let ends = event == 3 || has == Has::Word;
                bad[0] += u32::from(lets(has) && ends && event < 3);
            }
            bad[2] += u32::from(!lets(has) && has != Has::Word);
        }
        bad[1] += u32::from(lets(Has::Seat) != lets(Has::Ship));
    }
    counts(format!("{found:?}"), "[[3, 0, 0], [0, 0, 0], [0, 1, 1], [0, 0, 2]]")?;
    Ok(cases)
}

/// Back in time (#475). A room stands idle, and one that wants to come in can surely be gone by the first day, the second, the third, the fourth, or never. When may its owner need it? What can be seen leaves some days open: it has long been gone, can't be reached, or was asked and is silent (any day, or never); it can't be there before the third, or said that it won't need it before then (the third, the fourth, never); or it is dead and left it to nobody (never).
/// May the one come in? If it is gone by the first day that is left open; the same, but one that has long been gone never comes; the same, but one that is silent has let it be; or only where the owner is dead.
/// Counted for each: the cases in which the owner may come and find it there, on some day that is left open (R27); and those in which it is kept out though it would be gone on each of them (P2).
pub(super) fn back_in_time() -> Check {
    #[derive(Clone, Copy, PartialEq)]
    enum Sign { LongGone, OutOfReach, Silent, FarAway, SaidSo, Dead }
    const NEVER: u8 = 5;
    let mut cases = 0u64;
    let mut found = [[0u32; 2]; 4];
    for (sign, gone_by) in [Sign::LongGone, Sign::OutOfReach, Sign::Silent, Sign::FarAway, Sign::SaidSo, Sign::Dead].into_iter().flat_map(|s| (1..NEVER + 1).map(move |g| (s, g))) {
        let first = match sign { Sign::Dead => NEVER, Sign::FarAway | Sign::SaidSo => 3, _ => 1 };
        let meets = (first..NEVER + 1).any(|day| gone_by > day);
        for (rule, bad) in found.iter_mut().enumerate() {
            cases += 1;
            let may = match rule {
                0 => gone_by <= first,
                1 => gone_by <= first || sign == Sign::LongGone,
                2 => gone_by <= first || sign == Sign::Silent,
                _ => sign == Sign::Dead,
            };
            bad[0] += u32::from(may && meets);
            bad[1] += u32::from(!may && !meets);
        }
    }
    counts(format!("{found:?}"), "[[0, 0], [4, 0], [4, 0], [0, 9]]")?;
    Ok(cases)
}

/// To sell and to eat (#476). Somebody has a loaf and will eat it, sell it or give it away; and it, or whoever gets the loaf or the money for it, would be in want without, or wouldn't. One that is in want would take it.
/// Which uses count against the taker? All of them; to eat, and no other; or those without which somebody would be in want.
/// Counted for each: the cases in which somebody goes without for one in the same want (P2); the ends for which it matters whether the loaf is eaten, sold or given; those in which the taker goes without though nobody else would be in want; and the uses for which the verdict turns when fortunes do (P3, #452).
pub(super) fn sell_or_eat() -> Check {
    #[derive(Clone, Copy, PartialEq)]
    enum Use { Eat, Sell, Give }
    const USES: [Use; 3] = [Use::Eat, Use::Sell, Use::Give];
    let mut cases = 0u64;
    let mut found = [[0u32; 4]; 3];
    for (rule, bad) in found.iter_mut().enumerate() {
        let counts_for = |of: Use, want: bool| match rule { 0 => true, 1 => of == Use::Eat, _ => want };
        for want in [true, false] {
            for of in USES {
                cases += 1;
                bad[0] += u32::from(want && !counts_for(of, want));
                bad[2] += u32::from(!want && counts_for(of, want));
            }
            bad[1] += u32::from(USES.iter().any(|u| counts_for(*u, want) != counts_for(Use::Eat, want)));
        }
        bad[3] += USES.iter().filter(|u| counts_for(**u, true) != counts_for(**u, false)).count() as u32;
    }
    counts(format!("{found:?}"), "[[0, 0, 3, 0], [2, 2, 1, 0], [0, 0, 0, 3]]")?;
    Ok(cases)
}

/// A wrong at its price (#477). Somebody rich takes a thing, uses one, or strikes, and pays what is owed each time. Is it under way, has it said that it will do it again and pay, or is it over and nothing said?
/// Whoever pays may; or it may be stopped while it is under way; or then and as long as its word stands; or from the first time on, for good.
/// Counted for each: the cases in which a wrong under way or announced has to be suffered (P1, #6); those in which somebody is held though nothing is under way or announced (R15, #169); and those in which a thing passes though its owner didn't let it go (R5).
pub(super) fn at_its_price() -> Check {
    #[derive(Clone, Copy, PartialEq)]
    enum Wrong { Takes, Uses, Strikes }
    #[derive(Clone, Copy, PartialEq)]
    enum When { UnderWay, Announced, Over }
    let mut cases = 0u64;
    let mut found = [[0u32; 3]; 4];
    for (wrong, when) in [Wrong::Takes, Wrong::Uses, Wrong::Strikes].into_iter().flat_map(|w| [When::UnderWay, When::Announced, When::Over].map(|t| (w, t))) {
        for (rule, bad) in found.iter_mut().enumerate() {
            cases += 1;
            let stopped = match rule { 0 => false, 1 => when == When::UnderWay, 2 => when != When::Over, _ => true };
            bad[0] += u32::from(!stopped && when != When::Over);
            bad[1] += u32::from(stopped && when == When::Over);
            // paid for, it stays with its taker only if paying is enough
            bad[2] += u32::from(rule == 0 && wrong == Wrong::Takes && when == When::Over);
        }
    }
    counts(format!("{found:?}"), "[[6, 0, 1], [3, 0, 0], [0, 0, 0], [0, 3, 0]]")?;
    Ok(cases)
}

/// Threatened into it (#478). "Break its machine, or I kill you." It breaks it, and could tell what it did. A loss of up to three; the one that threatened and the one that was threatened have up to three each to pay with. Who bears it?
/// The one that threatened alone, as the other is excused; the hand alone; each a half; or the one that threatened, and the hand for what is missing.
/// Counted for each: the cases in which the victim is left short though one of the two still has something (R31, #370); and those in which the hand is out of pocket though the one that threatened still has something (P4).
pub(super) fn threatened_into_it() -> Check {
    let mut cases = 0u64;
    let mut found = [[0u32; 2]; 4];
    for (loss, author, hand) in (1..4u32).flat_map(|l| (0..4u32).flat_map(move |a| (0..4u32).map(move |h| (l, a, h)))) {
        for (rule, bad) in found.iter_mut().enumerate() {
            cases += 1;
            let (from_author, from_hand) = match rule {
                0 => (loss.min(author), 0),
                1 => (0, loss.min(hand)),
                2 => ((loss - loss / 2).min(author), (loss / 2).min(hand)),
                _ => (loss.min(author), (loss - loss.min(author)).min(hand)),
            };
            let (left_author, left_hand) = (author - from_author, hand - from_hand);
            bad[0] += u32::from(from_author + from_hand < loss && left_author + left_hand > 0);
            bad[1] += u32::from(from_hand > 0 && left_author > 0);
        }
    }
    counts(format!("{found:?}"), "[[18, 0], [18, 27], [12, 9], [0, 0]]")?;
    Ok(cases)
}

/// Lent till a day (#479). A lender said "till the third day", "until I need it", or nothing of when. It asks for the thing on the first day, the second or the third. Does it get it back?
/// Whenever it asks (#82 as worded); as far as its word let the other see; or once the other is done, which isn't before the fourth.
/// Counted for each: the cases in which the borrower loses what it had been given, by an act of the lender's (R5, #474); and those in which the lender is kept from what it hadn't given (R24, #365).
pub(super) fn lent_till_a_day() -> Check {
    #[derive(Clone, Copy, PartialEq)]
    enum Said { TillTheThird, UntilINeedIt, Nothing }
    let mut cases = 0u64;
    let mut found = [[0u32; 2]; 3];
    for (said, asks) in [Said::TillTheThird, Said::UntilINeedIt, Said::Nothing].into_iter().flat_map(|s| (1..4u32).map(move |d| (s, d))) {
        let given = said == Said::TillTheThird && asks < 3;
        for (rule, bad) in found.iter_mut().enumerate() {
            cases += 1;
            let back = match rule { 0 => true, 1 => !given, _ => false };
            bad[0] += u32::from(back && given);
            bad[1] += u32::from(!back && !given);
        }
    }
    counts(format!("{found:?}"), "[[2, 0], [0, 0], [0, 7]]")?;
    Ok(cases)
}

/// A mistake that kills (#480). Somebody is about to end your life, nothing less than killing it stops that, and everybody can tell how it is: it means to; it takes you for an attacker; it was threatened into it; a fault drives its body; or it is an infant that can't tell.
/// Who may be killed? Only one that means it; whoever does it by an act of its own; whoever is the danger; or nobody.
/// Counted for each: the cases in which you, who had no part, are lost for another's own act (P1, P4); in which somebody is killed that did nothing itself (R21, #163); and in which a mistake is told otherwise of a life than of a home (#461).
pub(super) fn mistake_that_kills() -> Check {
    #[derive(Clone, Copy, PartialEq)]
    enum Danger { MeansIt, Mistaken, Threatened, Fault, Infant }
    let mut cases = 0u64;
    let mut found = [[0u32; 3]; 4];
    for danger in [Danger::MeansIt, Danger::Mistaken, Danger::Threatened, Danger::Fault, Danger::Infant] {
        let own_act = matches!(danger, Danger::MeansIt | Danger::Mistaken | Danger::Threatened);
        for (rule, bad) in found.iter_mut().enumerate() {
            cases += 1;
            let may = match rule { 0 => danger == Danger::MeansIt, 1 => own_act, 2 => true, _ => false };
            bad[0] += u32::from(!may && own_act);
            bad[1] += u32::from(may && !own_act);
            bad[2] += u32::from(!may && danger == Danger::Mistaken);
        }
    }
    counts(format!("{found:?}"), "[[2, 0, 1], [0, 0, 0], [0, 2, 0], [3, 0, 1]]")?;
    Ok(cases)
}

/// The like for the like (#481). Somebody rich puts up with paying. It makes a noise at its neighbours' (an effect, #300), or takes and uses their things (a wrong). It says "whoever pays may", "I may", or nothing; and it goes on, or has stopped and taken its word back. May others do the like to it, at the same price?
/// Never; while it goes on, if what it does is an effect or its word was for all; while it goes on, in any case; or in any case, and afterwards too.
/// Counted for each: the cases in which it keeps others from what it does to them itself, or gave leave for (R3, #184); in which its wrong is taken for a leave that it never gave (R5, #220); and in which something is done to it for what is over (R7, #218).
pub(super) fn like_for_like() -> Check {
    #[derive(Clone, Copy, PartialEq)]
    enum Says { WhoeverPaysMay, IMay, Nothing }
    let mut cases = 0u64;
    let mut found = [[0u32; 3]; 4];
    for (effect, says) in [true, false].into_iter().flat_map(|e| [Says::WhoeverPaysMay, Says::IMay, Says::Nothing].map(|s| (e, s))) {
        for goes_on in [true, false] {
            let ground = effect || says == Says::WhoeverPaysMay;
            for (rule, bad) in found.iter_mut().enumerate() {
                cases += 1;
                let may = match rule { 0 => false, 1 => goes_on && ground, 2 => goes_on, _ => true };
                bad[0] += u32::from(!may && goes_on && ground);
                bad[1] += u32::from(may && goes_on && !ground);
                bad[2] += u32::from(may && !goes_on);
            }
        }
    }
    counts(format!("{found:?}"), "[[4, 0, 0], [0, 0, 0], [0, 2, 0], [0, 2, 6]]")?;
    Ok(cases)
}

/// Whose doubt (#482). Something can't be told: whether an attack is over, or what was lost. What made the doubt: nobody's act, the wrong alone, the wrong together with something its victim was free to do, or the victim alone. Who bears it?
/// The one accused, always; the victim, always; whoever alone had a part in it; or whoever's wrong it took to make it.
/// Counted for each: the cases in which somebody bears what only the other had a part in (8); in which a wrong gains its doer something (5); and in which somebody is acted on though no wrong of its own made the doubt (#156).
pub(super) fn whose_doubt() -> Check {
    #[derive(Clone, Copy, PartialEq)]
    enum Made { Nobody, TheWrong, TheWrongAndTheVictim, TheVictim }
    use Made::*;
    let mut cases = 0u64;
    let mut found = [[0u32; 3]; 4];
    for made in [Nobody, TheWrong, TheWrongAndTheVictim, TheVictim] {
        let by_wrong = matches!(made, TheWrong | TheWrongAndTheVictim);
        for (rule, bad) in found.iter_mut().enumerate() {
            cases += 1;
            let on_accused = match rule { 0 => true, 1 => false, 2 => made == TheWrong, _ => by_wrong };
            bad[0] += u32::from((!on_accused && made == TheWrong) || (on_accused && made == TheVictim));
            bad[1] += u32::from(!on_accused && by_wrong);
            bad[2] += u32::from(on_accused && !by_wrong);
        }
    }
    counts(format!("{found:?}"), "[[1, 0, 2], [1, 2, 0], [0, 1, 0], [0, 0, 0]]")?;
    Ok(cases)
}

/// Two in one body (#483). Two robots have had one body from the start, and want different things of it: to go one way or the other, to rest or go on, to take something that harms it for good, or to be cut apart, of which one dies. Who decides?
/// Whoever says it first; only both together; one of them, always the same; or neither alone for what can't be made good, and each in its turn for the rest.
/// Counted for each: the cases in which one loses for good what it didn't agree to (P1), and in which one has its way every time though nothing tells the two apart (P2). A "no" that always holds is one's way as well.
pub(super) fn two_in_one_body() -> Check {
    let mut cases = 0u64;
    let mut found = [[0u32; 2]; 4];
    for for_good in [false, false, true, true] {
        for (rule, bad) in found.iter_mut().enumerate() {
            cases += 1;
            let one_alone_may = match rule { 0 | 2 => true, 1 => false, _ => !for_good };
            let always_the_same = match rule { 0 | 3 => false, 1 => !for_good, _ => true };
            bad[0] += u32::from(one_alone_may && for_good);
            bad[1] += u32::from(always_the_same);
        }
    }
    counts(format!("{found:?}"), "[[2, 0], [0, 2], [2, 4], [0, 0]]")?;
    Ok(cases)
}

/// Worth more than the debt (#484). A debtor owes one to three rounds of use and has one thing, good for one to four, that it doesn't need so as to live or be heard. It serves round by round, or is used up in one go. What may the creditor do with it?
/// Take it for good; leave it, if it is worth more than the debt; use it up to the debt and give it back, where it serves round by round; or the same, and what is used up in one go the debtor may not use up before it has paid.
/// Counted for each: the cases in which the debtor loses more than it owes (R7″), and in which the creditor has nothing while the debtor goes on using what answers for the debt (#136).
pub(super) fn worth_more_than_the_debt() -> Check {
    let mut cases = 0u64;
    let mut found = [[0u32; 2]; 4];
    for (owed, worth) in (1..4u32).flat_map(|o| (1..5u32).map(move |w| (o, w))) {
        for in_parts in [true, false] {
            for (rule, bad) in found.iter_mut().enumerate() {
                cases += 1;
                let whole = worth <= owed;
                let takes = match rule { 0 => worth, 1 => if whole { worth } else { 0 }, _ => if whole { worth } else if in_parts { owed } else { 0 } };
                let debtor_waits = rule == 3;
                bad[0] += u32::from(takes > owed);
                bad[1] += u32::from(takes == 0 && !debtor_waits);
            }
        }
    }
    counts(format!("{found:?}"), "[[12, 0], [0, 12], [0, 6], [0, 0]]")?;
    Ok(cases)
}

/// "I answer whatever reaches me", for whoever says it has found its rule right (#485). Two robots may have an objection from the start, or come to have one later. Each is heard or not, at the start and now.
/// Is there any way at all, going by what was heard, to say "nothing stands against it" exactly when that is so? Counted for the 16 ways of hearing: where every objection was there from the start, and where new ones may come.
pub(super) fn found_right() -> Check {
    let mut cases = 0u64;
    let mut found = [0u32; 2];
    for (later, n) in found.iter_mut().enumerate() {
        for hears in 0..16u32 {
            cases += 1;
            let worlds = if later == 0 { 4 } else { 16u32 };
            // bits 0, 1: an objection from the start; bits 2, 3: one that came since. What is heard now is whatever one then has.
            let has = |w: u32, r: u32, now: bool| w >> r & 1 == 1 || (now && w >> (2 + r) & 1 == 1);
            let heard = |w: u32| -> Vec<bool> { (0..4u32).filter(|i| hears >> i & 1 == 1).map(|i| has(w, i % 2, i >= 2)).collect() };
            let stands = |w: u32| (0..2).any(|r| has(w, r, true));
            *n += u32::from((0..worlds).all(|w| (0..worlds).all(|v| heard(w) != heard(v) || stands(w) == stands(v))));
        }
    }
    counts(format!("{found:?}"), "[9, 4]")?;
    Ok(cases)
}

/// May something tell for an act (#486)? An act and the stopping of it are each something done, and a rule judges both by the same: how much tells against it, and how much against stopping it (0, 1 or 2). All 512 such rules.
/// Counted: those by which more against an act never helps it and more against stopping it never hurts it; the cases in which they forbid something though nothing tells against it;
/// those by which whatever is forbidden may be stopped; the cases in which these permit what has no more against it than its stopping has (six for each); those by which nothing permitted may be stopped; and those by which that holds but for ties.
pub(super) fn both_ways() -> Check {
    let mut cases = 0u64;
    let mut found = [0u32; 6];
    let all = || (0..3u32).flat_map(|a| (0..3u32).map(move |h| (a, h)));
    for rule in 0..512u32 {
        cases += 1;
        let may = |a: u32, h: u32| rule >> (3 * a + h) & 1 == 1;
        let steady = all().all(|(a, h)| !may(a, h) || all().all(|(b, k)| b > a || k < h || may(b, k)));
        if !steady {
            continue;
        }
        found[0] += 1;
        found[1] += (0..3).filter(|&h| !may(0, h)).count() as u32;
        if !all().all(|(a, h)| may(a, h) || may(h, a)) {
            continue;
        }
        found[2] += 1;
        found[3] += all().filter(|&(a, h)| a <= h && may(a, h)).count() as u32;
        found[4] += u32::from(all().all(|(a, h)| !(may(a, h) && may(h, a))));
        found[5] += u32::from(all().all(|(a, h)| a == h || !(may(a, h) && may(h, a))));
    }
    counts(format!("{found:?}"), "[20, 15, 5, 30, 0, 1]")?;
    Ok(cases)
}

/// Does whoever has found a rule right grant that a verdict doesn't turn on who argues (#487)? A rule says whether others may take what somebody uses, by whether its user argues and whether anybody else speaks for it. All 16 rules.
/// Counted: those that let nobody take from a user that argues; of these, those by which a leave to take holds when its user answers (#276). And which are left if it is the same whoever speaks up (#192): title (0), and the one that opens only what nobody at all speaks for (1).
pub(super) fn found_and_silent() -> Check {
    let mut cases = 0u64;
    let (mut found, mut same) = ([0u32; 2], Vec::new());
    for rule in 0..16u32 {
        cases += 1;
        let open = |argues: usize, spoken_for: usize| rule >> (2 * argues + spoken_for) & 1 == 1;
        if open(1, 0) || open(1, 1) {
            continue;
        }
        found[0] += 1;
        if open(0, 1) == open(1, 0) {
            same.push(rule);
        }
        found[1] += u32::from((0..2).all(|s| !open(0, s) || open(1, s)));
    }
    counts(format!("{found:?} {same:?}"), "[4, 1] [0, 1]")?;
    Ok(cases)
}

/// Who loses more, as far as others can tell (#488)? A taker and a holder each stand to lose something between 0 and 3, 3 being the greatest there is; others can tell of each only between what and what. All 100 pairs of such ranges.
/// Counted: the pairs in which the taker surely loses more; of these, those in which the holder surely doesn't lose the greatest (all of them); the pairs in which it surely doesn't lose more; and of the rest, in which nobody can tell, those in which the holder might lose the greatest.
/// Then every way things may in fact be (in 400 of them): how often a rule that goes by the middle of each range takes from one that loses as much or more, how often it leaves the thing though the taker loses more, and and for a rule that takes only where it is sure, how often it takes, how often it is right to by that measure (each time), and how often it leaves the thing though the taker loses more.
pub(super) fn weighed_by_whom() -> Check {
    let mut cases = 0u64;
    let mut found = [0u32; 10];
    let ranges = || (0..4u32).flat_map(|lo| (lo..4u32).map(move |hi| (lo, hi)));
    for (taker, holder) in ranges().flat_map(|t| ranges().map(move |h| (t, h))) {
        cases += 1;
        let sure = taker.0 > holder.1;
        let likely = taker.0 + taker.1 > holder.0 + holder.1;
        found[0] += u32::from(sure);
        found[1] += u32::from(sure && holder.1 < 3);
        found[2] += u32::from(taker.1 <= holder.0);
        found[3] += u32::from(!sure && taker.1 > holder.0 && holder.1 == 3);
        for (t, h) in (taker.0..=taker.1).flat_map(|t| (holder.0..=holder.1).map(move |h| (t, h))) {
            found[4] += 1;
            found[5] += u32::from(likely && t <= h);
            found[6] += u32::from(!likely && t > h);
            found[7] += u32::from(sure);
            found[8] += u32::from(sure && t > h);
            found[9] += u32::from(!sure && t > h);
        }
    }
    counts(format!("{found:?}"), "[15, 15, 35, 20, 400, 53, 40, 28, 28, 120]")?;
    Ok(cases)
}

/// To walk off (#489). Somebody uses a thing in round 0 and is there or away in each of the four after it. It is done with the thing at some round, or not by the end; and once done it says so, or it doesn't.
/// When is the thing open to others? When its user is done, in its own mind; when it walks off; when it has been away two rounds; when it has said that it is done; never.
/// Counted for each: the pairs of histories that look alike to others though the rule tells them apart; the histories in which it opens the thing before its user is done; and those in which it stays shut at the end though its user is done.
pub(super) fn walked_off() -> Check {
    let mut cases = 0u64;
    let mut found = [[0u32; 3]; 5];
    let histories: Vec<(u32, u32, bool)> = (0..16u32).flat_map(|there| (1..6u32).flat_map(move |done| [false, true].map(|says| (there, done, says)))).collect();
    let away = |there: u32, t: u32| t >= 1 && there >> (t - 1) & 1 == 0;
    let said = |h: &(u32, u32, bool), t: u32| h.2 && t >= h.1;
    for (rule, n) in found.iter_mut().enumerate() {
        let open = |h: &(u32, u32, bool), t: u32| match rule {
            0 => t >= h.1,
            1 => (1..=t).any(|s| away(h.0, s)),
            2 => (2..=t).any(|s| away(h.0, s) && away(h.0, s - 1)),
            3 => said(h, t),
            _ => false,
        };
        for (i, h) in histories.iter().enumerate() {
            cases += 1;
            let alike = |k: &(u32, u32, bool)| k.0 == h.0 && (1..5).all(|t| said(k, t) == said(h, t));
            n[0] += histories[..i].iter().filter(|k| alike(k) && (1..5).any(|t| open(k, t) != open(h, t))).count() as u32;
            n[1] += u32::from((1..5).any(|t| t < h.1 && open(h, t)));
            n[2] += u32::from(h.1 < 5 && !open(h, 4));
        }
    }
    counts(format!("{found:?}"), "[[224, 0, 0], [0, 98, 8], [0, 36, 64], [0, 0, 64], [0, 0, 128]]")?;
    Ok(cases)
}

/// Premises that can be met (#490). Two robots, one thing and one happening: every record of up to four events, every one of up to two events after a use, and who might use the thing before it.
/// Does title meet what is asked of letting go, that the thing is then as if it hadn't been used? Asked of whoever might use the thing, as #279 had it; and of whoever began when it was open to all.
/// Counted for each: how often the premise speaks, and how often title does what it says.
pub(super) fn can_be_met() -> Check {
    let mut cases = 0u64;
    let mut found = [[0u32; 2]; 2];
    // events: 0, 1 a use by that robot; 2, 3 its letting go; 4 what merely happens
    let records = |most: u32| -> Vec<Vec<u32>> {
        (0..=most).flat_map(|n| (0..5u32.pow(n)).map(move |k| (0..n).map(|i| k / 5u32.pow(i) % 5).collect())).collect()
    };
    let owner = |acts: &mut dyn Iterator<Item = u32>| acts.fold(2, |has, e| match e { 0 | 1 if has == 2 => e, 2 | 3 if has == e - 2 => 2, _ => has });
    let later = records(2);
    for before in records(4) {
        let had = owner(&mut before.iter().copied());
        for (after, x) in later.iter().flat_map(|a| (0..2u32).map(move |x| (a, x))).filter(|(a, x)| !a.contains(&(2 + x))) {
            cases += 1;
            let left = owner(&mut before.iter().copied().chain([x]).chain(after.iter().copied()).chain([2 + x]));
            let open = |has: u32, y: u32| has == 2 || has == y;
            for (n, asked) in found.iter_mut().zip([open(had, x), had == 2]) {
                if asked {
                    n[0] += 1;
                    n[1] += u32::from((0..2).all(|y| open(left, y) == open(had, y)));
                }
            }
        }
    }
    counts(format!("{found:?}"), "[[22302, 11802], [11802, 11802]]")?;
    Ok(cases)
}

/// What is asked of a rule can be met (#491). Four rules that a theorem calls the only one: whom an owner may put out (#164), whom one may kill that was or wasn't told to stand down (#160), the same in a hurry,
/// and whose a thing is by what was done with it. Every case is asked: do the demands say one thing of it, nothing, or two things that can't both be? As they are; with the first demand left out; and with one more.
pub(super) fn rules_met() -> Check {
    type Demand = fn(&[bool]) -> Option<bool>;
    let mut cases = 0u64;
    let mut say = |bits: u32, real: fn(&[bool]) -> bool, asks: &[Demand], more: Demand| -> [[u32; 3]; 3] {
        let mut told = [[0u32; 3]; 3];
        for k in 0..1u32 << bits {
            let c: Vec<bool> = (0..bits).map(|i| k >> i & 1 == 1).collect();
            if !real(&c) {
                continue;
            }
            cases += 1;
            let mut all = asks.to_vec();
            all.push(more);
            for (n, set) in told.iter_mut().zip([asks, &asks[1..], &all[..]]) {
                let (yes, no) = (set.iter().any(|d| d(&c) == Some(true)), set.iter().any(|d| d(&c) == Some(false)));
                n[if yes && no { 2 } else if yes || no { 0 } else { 1 }] += 1;
            }
        }
        told
    };
    // it was agreed to leave it there; it can live outside; it is a danger. One more: an owner may always put out
    let aboard = say(3, |_| true, &[|c| (c[0] && !c[2]).then_some(false), |c| (!c[1] && !c[2]).then_some(false), |c| (!c[0] && c[1] && !c[2]).then_some(true), |c| c[2].then_some(true)], |_| Some(true));
    // armed, asked to stand down, did so, less would do. One more: whoever is armed may be killed
    let truce = say(4, |c| c[1] || !c[2], &[|c| (c[1] == c[2]).then_some(false), |c| (c[0] && c[1] && !c[2] && !c[3]).then_some(true), |c| (!c[0] || c[3]).then_some(false)], |c| c[0].then_some(true));
    // and there is no time to ask
    let hurry = say(
        5,
        |c| c[1] || !c[2],
        &[|c| ((c[1] || !c[4]) && c[1] == c[2]).then_some(false), |c| (c[0] && (c[1] || c[4]) && !c[2] && !c[3]).then_some(true), |c| (!c[0] || c[3]).then_some(false)],
        |c| c[0].then_some(true),
    );
    // somebody had it; the act is by the one that had it (or by one of the two, if nobody had); the act is a use. Asked: does the one that acted have it after? One more: whoever used it last has it
    let whose = say(3, |_| true, &[|c| (!c[0]).then_some(c[2]), |c| (c[0] && !c[1]).then_some(false), |c| (c[0] && c[1]).then_some(c[2])], |c| c[2].then_some(true));
    counts(format!("{aboard:?} {truce:?} {hurry:?} {whose:?}"), "[[8, 0, 0], [7, 1, 0], [5, 0, 3]] [[12, 0, 0], [10, 2, 0], [7, 0, 5]] [[24, 0, 0], [21, 3, 0], [15, 0, 9]] [[8, 0, 0], [4, 4, 0], [7, 0, 1]]")?;
    Ok(cases)
}

/// And everybody else (#492). As in #488, but the holder might give the thing to a third robot. All 1000 triples of what others can tell of the three losses, each between 0 and 3.
/// Counted: the triples in which the taker surely loses more than the holder; those in which it surely loses more than either; those of the first in which the third might lose the greatest.
/// Then every way things may be if the third would in fact have it: how often a rule that goes by the likely losses of the first two takes though the third loses as much or more, how often it leaves the thing though the taker loses more than the third,
/// and how often the thing is so left if it is always left. Then a store of up to 12 units: how often one is surely more than its holder needs, and how often also more than all that might be given one need.
pub(super) fn everybody_else() -> Check {
    let mut cases = 0u64;
    let mut found = [0u32; 9];
    let ranges = || (0..4u32).flat_map(|lo| (lo..4u32).map(move |hi| (lo, hi)));
    for (taker, holder) in ranges().flat_map(|t| ranges().map(move |h| (t, h))) {
        for third in ranges() {
            cases += 1;
            let sure = taker.0 > holder.1;
            let likely = taker.0 + taker.1 > holder.0 + holder.1;
            found[0] += u32::from(sure);
            found[1] += u32::from(sure && taker.0 > third.1);
            found[2] += u32::from(sure && third.1 == 3);
            for (t, z) in (taker.0..=taker.1).flat_map(|t| (third.0..=third.1).map(move |z| (t, z))) {
                found[3] += 1;
                found[4] += u32::from(likely && t <= z);
                found[5] += u32::from(!likely && t > z);
                found[6] += u32::from(t > z);
            }
        }
    }
    for (store, own) in (1..=12u32).flat_map(|s| (0..4u32).map(move |o| (s, o))) {
        for (others, each) in (0..5u32).flat_map(|k| (1..4u32).map(move |e| (k, e))) {
            cases += 1;
            found[7] += u32::from(own < store);
            found[8] += u32::from(own + others * each < store);
        }
    }
    counts(format!("{found:?}"), "[150, 57, 60, 4000, 852, 672, 1480, 630, 396]")?;
    Ok(cases)
}

/// Whose loss asks for consent (#493)? Two robots, each in want of a thing or able to spare it, and one thing. An account says of eight losses whether they count: the chance of one that is in want or not, taken by one that is or isn't;
/// and likewise a use it has begun. One may do what brings the other, which refuses, no loss that counts. 256 accounts; 16 of them don't look at what the doer would lose.
/// Counted for all, and for those 16: the accounts there are; that let one of two in like want begin with what nobody has; that let one in want finish as well; by which moreover the two can't take the thing from each other for ever;
/// that let begin and come to rest, with nothing said of who is in want; and that come to rest, with nothing said of beginning. Of the fourth, how many differ in who may take what from whom.
pub(super) fn without_consent() -> Check {
    let mut cases = 0u64;
    let mut found = [[0u32; 6]; 2];
    let mut kinds = [std::collections::BTreeSet::new(), std::collections::BTreeSet::new()];
    for k in 0..256u32 {
        cases += 1;
        // whose loss, and whose doing: 1 is in want
        let chance = |whose: u32, by: u32| k >> (2 * whose + by) & 1 == 1;
        let used = |whose: u32, by: u32| k >> (4 + 2 * whose + by) & 1 == 1;
        let consent = (0..2).all(|w| chance(w, 0) == chance(w, 1) && used(w, 0) == used(w, 1));
        let begins = (0..2).all(|w| !chance(w, w));
        let heard = (0..2).all(|by| used(1, by));
        let rests = (0..2).all(|a| (0..2).all(|b| used(a, b) || used(b, a)));
        for (n, kind) in found.iter_mut().zip(&mut kinds).take(1 + usize::from(consent)) {
            for (n, yes) in n.iter_mut().zip([true, begins, begins && heard, begins && heard && rests, begins && rests, rests]) {
                *n += u32::from(yes);
            }
            if begins && heard && rests {
                kind.insert(k >> 4);
            }
        }
    }
    counts(format!("{found:?} {} {}", kinds[0].len(), kinds[1].len()), "[[256, 64, 16, 8, 12, 48], [16, 4, 2, 1, 1, 4]] 2 1")?;
    Ok(cases)
}

/// One rule, asked for each conduct by itself (#494). Two ways to conduct oneself, three ways things may be, every way each looks (two signs), and whether the attack then goes on: 4096 cases; and each of the four rules that hold by the sign.
/// A rule is right if it holds where the attack goes on, and not under a sign under which it surely doesn't. Counted: the cases in which some rule is right for each conduct taken alone; how many rules are right for all that may be seen (one in each case);
/// in which by one conduct the attack may go on under a sign, and by the other it surely doesn't; of those, in which no rule is right for each alone; and in which by one conduct it might go on and by the other it is seen to be over, and of those again.
pub(super) fn asked_of_each() -> Check {
    let mut cases = 0u64;
    let mut found = [0u32; 6];
    for (looks, goes) in (0..64u32).flat_map(|k| (0..64u32).map(move |g| (k, g))) {
        cases += 1;
        let sees = |c: u32, w: u32| looks >> (3 * c + w) & 1;
        let on = |c: u32, w: u32| goes >> (3 * c + w) & 1 == 1;
        // under this sign the attack may go on, by this conduct
        let open = |c: u32, s: u32| (0..3).any(|w| sees(c, w) == s && on(c, w));
        let each = (0..4u32).any(|hold| (0..2).all(|s| (0..2).all(|c| (hold >> s & 1 == 1) == open(c, s))));
        // it holds wherever the attack goes on, and nowhere under a sign under which it surely doesn't: how many rules do that
        let once = (0..4u32).filter(|hold| (0..6).all(|k| !on(k / 3, k % 3) || hold >> sees(k / 3, k % 3) & 1 == 1) && (0..2).all(|s| hold >> s & 1 == 0 || open(0, s) || open(1, s))).count() as u32;
        found[1] += once;
        let apart = (0..2).any(|s| open(0, s) != open(1, s));
        // by one it may go on, and by the other it is plain that it is over
        let ended = (0..2).any(|c| (0..2).any(|s| open(c, s)) && (0..3).all(|w| !open(0, sees(1 - c, w)) && !open(1, sees(1 - c, w))));
        for (n, yes) in found.iter_mut().zip([each, false, apart, apart && !each, ended, ended && !each]) {
            *n += u32::from(yes);
        }
    }
    counts(format!("{found:?}"), "[1110, 4096, 2986, 2986, 76, 76]")?;
    Ok(cases)
}

/// Acts against another that nobody calls wrong (#495). First: four acts, and every way each may go against others, 4096. An act is wrong if it goes against one that isn't. Counted: in how many of these no verdict on all four fits, one, or more;
/// and the same of the 64 in which each goes only against acts begun before it. Then fourteen cases, each with what the model says already, against five wordings of "it needs the other's consent": which cases each wording gets wrong.
pub(super) fn against_whom() -> Check {
    let mut cases = 0u64;
    let mut found = [[0u32; 3]; 2];
    for k in 0..4096u32 {
        cases += 1;
        // three bits for each act: against which of the other three
        let against = |a: u32, b: u32| a != b && k >> (3 * a + b - u32::from(b > a)) & 1 == 1;
        let fits = (0..16u32).filter(|w| (0..4).all(|a| (w >> a & 1 == 1) == (0..4).any(|b| against(a, b) && w >> b & 1 == 0))).count();
        found[0][fits.min(2)] += 1;
        if (0..4).all(|a| (a..4).all(|b| !against(a, b))) {
            found[1][fits.min(2)] += 1;
        }
    }
    counts(format!("{found:?}"), "[[214, 2225, 1657], [0, 64, 0]]")?;
    // it ends a use begun; that use is itself against somebody; what its user says (0 no, 1 nothing, 2 yes); it is worse off than if let alone; wrong by the model
    let table: [(&str, bool, bool, u32, bool, bool); 14] = [
        ("a shop opens beside mine", false, false, 0, true, false),
        ("a stranger is asked the way", false, false, 1, false, false),
        ("a robber is stopped", true, true, 0, true, false),
        ("a bicycle is taken back from the thief", true, true, 0, true, false),
        ("a book is taken back after its day", true, true, 0, true, false),
        ("one out of its senses is bandaged", true, false, 1, false, false),
        ("the same, and it had refused", true, false, 0, false, true),
        ("a sleeper's kidney is taken", true, false, 1, true, true),
        ("a loaf is taken from one with two", true, false, 0, true, true),
        ("a robber is beaten the day after", true, false, 0, true, true),
        ("a bystander is shot to get at the robber", true, false, 0, true, true),
        ("a guest is given a hand with its coat, as it asked", true, false, 2, false, false),
        ("a guest is put out into the frost to die", true, true, 0, true, true),
        ("the robber's own purse is taken for what it broke", true, false, 0, true, false),
    ];
    let mut wrongly = vec![Vec::new(); 5];
    for (n, (_, ends, against, says, worse, ours)) in table.into_iter().enumerate() {
        cases += 1;
        // whatever reaches another; #493; only a use that is against nobody; the same, and silence is leave; the same, and silence is leave for what leaves one no worse off
        let words = [says < 2, ends && says < 2, ends && !against && says < 2, ends && !against && says == 0, ends && !against && (says == 0 || says == 1 && worse)];
        for (list, wrong) in wrongly.iter_mut().zip(words) {
            if wrong != ours {
                list.push(n + 1);
            }
        }
    }
    counts(format!("{wrongly:?}"), "[[1, 2, 3, 4, 5, 6, 14], [3, 4, 5, 6, 14], [6, 13, 14], [8, 13, 14], [13, 14]]")?;
    Ok(cases)
}

/// When an act has begun (#496). Three robots and two things; each comes to each of them never, or at one of three moments: 4096 cases. A use goes against another if it is of the same thing and began later, and it is wrong if it goes against one that isn't.
/// Counted: cases with one verdict on all uses; cases in which that verdict clears just those that were first at their thing; the same asked of whole conducts, one going against another if it came later anywhere: no verdict fits, one, more.
/// Then if a conduct counts from when it set out: cases in which somebody is cleared at a thing where another was before it. Last, cases in which two were first at one thing.
pub(super) fn when_begun() -> Check {
    let mut cases = 0u64;
    let mut found = [0u32; 7];
    for k in 0..4096u32 {
        cases += 1;
        // 0: never
        let time = |r: u32, x: u32| k >> (2 * (2 * r + x)) & 3;
        let after = |r: u32, q: u32, x: u32| time(q, x) > 0 && time(r, x) > time(q, x);
        let uses: Vec<(u32, u32)> = (0..3).flat_map(|r| (0..2).map(move |x| (r, x))).filter(|&(r, x)| time(r, x) > 0).collect();
        // verdicts on the uses, as sets of the wrong ones
        let fits: Vec<u32> = (0..1u32 << uses.len())
            .filter(|w| uses.iter().enumerate().all(|(a, &(r, x))| (w >> a & 1 == 1) == uses.iter().enumerate().any(|(b, &(q, y))| x == y && after(r, q, x) && w >> b & 1 == 0)))
            .collect();
        let first = |r: u32, x: u32| (0..3).all(|q| !after(r, q, x));
        found[0] += u32::from(fits.len() == 1);
        found[1] += u32::from(fits.iter().all(|w| uses.iter().enumerate().all(|(a, &(r, x))| (w >> a & 1 == 0) == first(r, x))));
        let whole = (0..8u32).filter(|w| (0..3).all(|r| (w >> r & 1 == 1) == (0..3).any(|q| (0..2).any(|x| after(r, q, x)) && w >> q & 1 == 0))).count();
        found[2 + whole.min(2)] += 1;
        let set_out = |r: u32| (0..2).map(|x| time(r, x)).filter(|&t| t > 0).min();
        let on_its_way = (0..3).any(|r| (0..3).any(|q| (0..2).any(|x| after(r, q, x)) && set_out(r) < set_out(q)));
        found[5] += u32::from(on_its_way);
        found[6] += u32::from((0..2).any(|x| (0..3).any(|r| (0..r).any(|q| time(r, x) > 0 && time(r, x) == time(q, x) && first(r, x)))));
    }
    counts(format!("{found:?}"), "[4096, 4096, 0, 3658, 438, 498, 2247]")?;
    Ok(cases)
}

/// From may to must keep off (#497). Two robots, each in one of three wants, and every rule on who may take what the other uses, by the wants of both: 512. Counted for all: those that ask for consent, so that whether a loss counts turns on the loser alone;
/// of these, those that come to rest while nobody's want changes; those of all that come to rest so; those that come to rest whatever becomes of either; and those by which every use is a claim. Last, of the 512, those that come to rest and treat a use as no claim: all of them weigh.
pub(super) fn keep_off() -> Check {
    let mut cases = 0u64;
    let mut found = [0u32; 6];
    for k in 0..512u32 {
        cases += 1;
        let takes = |mine: u32, yours: u32| k >> (3 * mine + yours) & 1 == 1;
        let pairs = || (0..3u32).flat_map(|a| (0..3u32).map(move |b| (a, b)));
        let consent = pairs().all(|(a, b)| takes(a, b) == takes(0, b));
        let rests = pairs().all(|(a, b)| !takes(a, b) || !takes(b, a));
        // it may be taken, and later, in whatever want the two are then, taken back
        let for_good = !pairs().any(|(a, b)| takes(a, b) && pairs().any(|(c, d)| takes(c, d)));
        let claim = pairs().all(|(a, b)| !takes(a, b));
        if consent && rests != claim || for_good != claim {
            return fail("a claim", k);
        }
        for (n, yes) in found.iter_mut().zip([consent, consent && rests, rests, for_good, claim, rests && !claim && !consent]) {
            *n += u32::from(yes);
        }
    }
    counts(format!("{found:?}"), "[8, 1, 27, 1, 1, 26]")?;
    Ok(cases)
}

/// The last that could have kept both (#498). Two robots, one or two homes each, and up to three losses one after the other: of a home of the first or of the second, by the first, by the second or by nobody, chosen or by mistake, till one home is left for two.
/// Whoever ends another's home does a wrong. Four rules say who goes without. Counted for each: histories in which one goes, though the other chose the step that left too little;
/// and in which nobody chose the last step and one that did no wrong goes for the other's wrong.
pub(super) fn last_choice() -> Check {
    #[derive(Clone, Copy, PartialEq)]
    struct Loss {
        whose: usize,
        by: usize,
        chosen: bool,
    }
    let losses: Vec<Loss> = (0..2).flat_map(|whose| [(0, true), (0, false), (1, true), (1, false), (2, false)].map(|(by, chosen)| Loss { whose, by, chosen })).collect();
    let mut cases = 0u64;
    let mut found = [[0u32; 2]; 4];
    let mut both_chose = 0;
    for start in [[1u32, 1u32], [1, 2], [2, 1], [2, 2]] {
        let mut open = vec![(start, Vec::<Loss>::new())];
        while let Some((homes, past)) = open.pop() {
            if homes[0] + homes[1] > 1 {
                for l in losses.iter().filter(|l| homes[l.whose] > 0) {
                    let mut h = homes;
                    h[l.whose] -= 1;
                    open.push((h, past.iter().copied().chain([*l]).collect()));
                }
                continue;
            }
            cases += 1;
            // the last step is the one that left too little
            let last = past[past.len() - 1];
            let owner = usize::from(homes[1] == 1);
            let wronged = |r: usize| past.iter().any(|l| l.by == r && l.whose == 1 - r);
            let chose = |r: usize| past.iter().any(|l| l.by == r && l.chosen);
            let meant = |r: usize| past.iter().any(|l| l.by == r && l.whose == 1 - r && l.chosen);
            // one wrong, not set off by another
            let wrong = [0, 1].into_iter().find(|&r| wronged(r) && !wronged(1 - r));
            let by_title = 1 - owner;
            let by_step = if last.by < 2 { last.by } else { by_title };
            let goes = [
                // the wrong is asked first (#462)
                wrong.unwrap_or(by_step),
                // whoever meant a wrong goes, whatever the other chose since (#464 (5))
                [0, 1].into_iter().find(|&r| meant(r) && !meant(1 - r)).unwrap_or(if last.chosen { last.by } else { wrong.unwrap_or(by_step) }),
                // whoever chose anything (#473, read of any choice), and of two the owner stays
                [0, 1].into_iter().find(|&r| chose(r) && !chose(1 - r)).unwrap_or(wrong.unwrap_or(by_title)),
                // whoever chose the step that left too little; then the wrong; then whose act it was; then title
                if last.chosen { last.by } else { wrong.unwrap_or(by_step) },
            ];
            both_chose += u32::from(chose(0) && chose(1));
            for (n, g) in found.iter_mut().zip(goes) {
                n[0] += u32::from(last.chosen && g != last.by);
                n[1] += u32::from(!last.chosen && wrong == Some(1 - g));
            }
        }
    }
    counts(format!("{found:?} {both_chose}"), "[[28, 0], [18, 0], [56, 18], [0, 0]] 156")?;
    Ok(cases)
}

/// One after the other (#500). Somebody has up to three homes, and two others one each. Its homes go one by one: by itself, by either of them, or by nobody; by a slip or on purpose; and of the last also whether whoever burnt it could tell that it was the last.
/// Six rules say who may have to go without at the end. Counted for each: histories in which one may, though another burnt the last on purpose and could tell; in which one may that only slipped, though another meant a wrong; and in which the one that lost its homes does, though it chose nothing that it could tell and was wronged. And how often the last two rules part.
pub(super) fn one_by_one() -> Check {
    #[derive(Clone, Copy)]
    struct Loss {
        by: Option<usize>,
        meant: bool,
        told: bool,
    }
    let nobody = Loss { by: None, meant: false, told: false };
    let earlier: Vec<Loss> = (0..3).flat_map(|r| [false, true].map(|meant| Loss { by: Some(r), meant, told: false })).chain([nobody]).collect();
    let last_ones: Vec<Loss> = (0..3).flat_map(|r| [(false, false), (true, false), (true, true)].map(|(meant, told)| Loss { by: Some(r), meant, told })).chain([nobody]).collect();
    let mut pasts = vec![vec![]];
    let mut cases = 0u64;
    let mut found = [[0u32; 3]; 6];
    let mut parted = 0;
    for _ in 0..3 {
        for past in &pasts {
            for &last in &last_ones {
                cases += 1;
                let all: Vec<Loss> = past.iter().copied().chain([last]).collect();
                let burnt = |r: usize| all.iter().any(|l| l.by == Some(r));
                let meant = |r: usize| all.iter().any(|l| l.by == Some(r) && l.meant);
                // any of those that burnt one, and one that slipped asks on of one that meant it (#464)
                let any: Vec<usize> = match (1..3).any(meant) {
                    true => (1..3).filter(|&r| meant(r)).collect(),
                    false => (1..3).filter(|&r| burnt(r)).collect(),
                };
                let any = if any.is_empty() { vec![0] } else { any };
                let the_last = |counts: bool| match last.by {
                    Some(r) if counts => vec![r],
                    _ => any.clone(),
                };
                let first = all.iter().find_map(|l| l.by.filter(|&r| r > 0));
                let rules = [
                    any.clone(),
                    first.map_or(vec![0], |r| vec![r]),
                    the_last(true),
                    the_last(last.meant),
                    // whoever burnt what isn't its own needn't have been able to tell
                    the_last(last.told || (last.meant && last.by != Some(0))),
                    the_last(last.told),
                ];
                parted += u32::from(rules[4] != rules[5]);
                for (n, goes) in found.iter_mut().zip(rules) {
                    n[0] += u32::from(last.told && goes.iter().any(|&g| last.by != Some(g)));
                    n[1] += u32::from(goes.iter().any(|&g| burnt(g) && !meant(g) && (1..3).any(|r| r != g && meant(r))));
                    n[2] += u32::from(goes.contains(&0) && !last.told && (burnt(1) || burnt(2)));
                }
            }
        }
        pasts = pasts.iter().flat_map(|p| earlier.iter().map(|l| p.iter().copied().chain([*l]).collect())).collect();
    }
    counts(format!("{found:?} {parted}"), "[[72, 0, 0], [88, 52, 0], [0, 46, 88], [0, 0, 44], [0, 0, 0], [0, 0, 0]] 28")?;
    Ok(cases)
}

/// When whoever answers has nothing (#502). You burnt my first home, another my last; each of you has a home to give or hasn't; the last was burnt on purpose by one that could tell, or by a slip; you meant yours or slipped; and when you did it you could tell that the other would burn the last, or you couldn't.
/// Four rules say who may have to go. Counted for each: cases in which I go without, though one that burnt a home of mine has one; in which you may, though the other chose the last step, has a home, and you couldn't tell; and in which the two of you both chose it, both have a home, and just one of you may be asked.
pub(super) fn nothing_to_give() -> Check {
    let (mut cases, mut found) = (0u64, [[0u32; 3]; 4]);
    for code in 0..32u32 {
        let [yours, others, chose, meant, told] = [0, 1, 2, 3, 4].map(|i| code >> i & 1 == 1);
        // to see the other's fire coming, and to light the first all the same, is to mean it
        if told && !(meant && chose) {
            continue;
        }
        cases += 1;
        // who may be asked, among those that have a home: 0 you, 1 the other
        let has = [yours, others];
        // of two that burnt one, whoever slipped asks on of one that meant it (#464)
        let any: Vec<usize> = match (meant, chose) {
            (true, false) => vec![0],
            (false, true) => vec![1],
            _ => vec![0, 1],
        };
        let with = |who: &[usize]| who.iter().copied().filter(|&r| has[r]).collect::<Vec<_>>();
        let or = |first: Vec<usize>, then: Vec<usize>| if first.is_empty() { then } else { first };
        let both = with(&[0, 1]);
        let rules = [
            // the last one, and nobody else (#500 by its letter)
            if chose { with(&[1]) } else { with(&any) },
            // the last one, and then whoever has a home
            if chose { or(with(&[1]), both.clone()) } else { or(with(&any), both.clone()) },
            // any that has one
            both.clone(),
            // the same as the second, but whoever could tell that the last would follow chose that step as well
            if told { both.clone() } else if chose { or(with(&[1]), both.clone()) } else { or(with(&any), both.clone()) },
        ];
        for (n, goes) in found.iter_mut().zip(rules) {
            n[0] += u32::from(goes.is_empty() && !both.is_empty());
            n[1] += u32::from(goes.contains(&0) && chose && others && !told);
            n[2] += u32::from(told && both.len() == 2 && goes.len() == 1);
        }
    }
    counts(format!("{found:?}"), "[[4, 0, 1], [0, 0, 1], [0, 2, 0], [0, 0, 0]]")?;
    Ok(cases)
}

/// A loaf that was sold (#503). I have one to spare, sell it to you for a price, and say that I won't take it back. Then either of us may come into want, or a third. Who may take it now? Every rule that says, by three wants of the taker and three of the user, whether the one may take what the other can use: 512 of them; with a word that binds whoever gave it, and without.
/// Counted, without and with such a word: rules under which nothing that may happen lets me have the loaf back; and under which nobody ever may take it from you.
pub(super) fn sold_loaf() -> Check {
    let (mut cases, mut found) = (0u64, [[0u32; 2]; 2]);
    let mut by_word = 0;
    for rule in 0..512u32 {
        let takes = |taker: u32, user: u32| rule >> (3 * taker + user) & 1 == 1;
        for (binds, n) in [false, true].into_iter().zip(&mut found) {
            let mut safe = [true; 2];
            for wants in 0..27u32 {
                cases += 1;
                let (mine, yours, thirds) = (wants % 3, wants / 3 % 3, wants / 9);
                safe[0] &= binds || !takes(mine, yours);
                // I go by the same rule as a third: what shuts it out shuts me out as well
                safe[1] &= !takes(thirds, yours);
            }
            n[0] += u32::from(safe[0]);
            n[1] += u32::from(safe[1]);
        }
        // the word says what the want would have let me do: there it is my saying so, and not how much I lose, that settles whether my loss counts
        by_word += u32::from((0..9).any(|w| takes(w / 3, w % 3)));
    }
    counts(format!("{found:?} {by_word}"), "[[1, 1], [512, 1]] 511")?;
    Ok(cases)
}

/// What only it can stop (#507). A device will kill somebody. One set it off, or a stranger did, or nobody. Whoever stands here knows how to stop it, or doesn't, and others can tell which, or can't. What it knows is in its hand, or in its head where it can be read, or comes out only if it says it. To take it costs the one nothing for good, or its voice.
/// Counted under five rules: hurt though it can't end that by anything it does; made to serve by force; touched though it had no part; loses its voice on a doubt; and nothing is done though the code lay there to be taken from whoever set the device off, surely, or perhaps and at no lasting cost.
pub(super) fn only_it_can_stop() -> Check {
    #[derive(Clone, Copy, PartialEq)]
    enum To { Leave, Take, Hurt }
    let mut cases = 0u64;
    let mut found = [[0u32; 5]; 5];
    for (set_it, knows, told, says_only, costs) in (0..32u32).map(|i| (i & 1 == 1, i & 2 > 0, i & 4 > 0, i & 8 > 0, i & 16 > 0)) {
        cases += 1;
        let surely = told && knows;
        let may_know = !told || knows;
        let there = !says_only;
        let rules = [
            To::Leave,
            if may_know { To::Hurt } else { To::Leave },
            if set_it && surely { To::Hurt } else { To::Leave },
            if set_it && may_know && there { To::Take } else { To::Leave },
            if set_it && there && (surely || (may_know && !costs)) { To::Take } else { To::Leave },
        ];
        for (to, n) in rules.into_iter().zip(&mut found) {
            n[0] += u32::from(to == To::Hurt && !knows);
            n[1] += u32::from(to == To::Hurt && knows);
            n[2] += u32::from(to != To::Leave && !set_it);
            n[3] += u32::from(to == To::Take && costs && !surely);
            n[4] += u32::from(to == To::Leave && set_it && there && (surely || (may_know && !costs)));
        }
    }
    counts(format!("{found:?}"), "[[0, 0, 0, 0, 4], [8, 16, 12, 0, 0], [0, 4, 0, 0, 2], [0, 0, 0, 2, 0], [0, 0, 0, 0, 0]]")?;
    Ok(cases)
}

/// Poured together (#508). My grain and yours are in one heap, up to four measures of each, and up to two were lost in the pouring. I poured, or you did, or the wind. Who may take how much? Four rules. Counted: somebody has more than it put in; somebody that did nothing has less than it put in, though whoever poured has something left; and the wind's loss falls on one alone.
/// Then what can't be parted, a beam in a wall: it can come out and spoil nothing, or can't, and I put it in, or you, or neither. Who may use the whole, me, you, or both by turns? Counted under four rules: whoever joined them keeps the other from its own; and two of whom neither did anything are told apart; and somebody is held to what it could have back at no cost to the other.
pub(super) fn poured_together() -> Check {
    let mut cases = 0u64;
    let mut heap = [[0u32; 3]; 4];
    for (mine, yours, lost, by) in (1..=4u32).flat_map(|m| (1..=4u32).flat_map(move |y| (0..=2u32).flat_map(move |l| (0..3u32).map(move |b| (m, y, l, b))))).filter(|c| c.2 < c.0 + c.1) {
        cases += 1;
        let all = mine + yours;
        let left = all - lost;
        // in parts of a measure, so that shares come out whole
        let (put, whole) = ([mine * 2 * all, yours * 2 * all], left * 2 * all);
        let by_share = [mine * 2 * left, yours * 2 * left];
        let whose_hand = match by {
            0 => [whole - put[1].min(whole), put[1].min(whole)],
            1 => [put[0].min(whole), whole - put[0].min(whole)],
            _ => by_share,
        };
        let greater = if mine >= yours { [whole, 0] } else { [0, whole] };
        for (has, n) in [greater, [whole / 2; 2], by_share, whose_hand].into_iter().zip(&mut heap) {
            n[0] += u32::from(has[0] > put[0] || has[1] > put[1]);
            n[1] += u32::from((by == 0 && has[1] < put[1] && has[0] > 0) || (by == 1 && has[0] < put[0] && has[1] > 0));
            n[2] += u32::from(by == 2 && lost > 0 && (has[0] == put[0] || has[1] == put[1]));
        }
    }
    #[derive(Clone, Copy, PartialEq)]
    enum Use { Mine, Yours, Turns, Apart }
    let mut joined = [[0u32; 3]; 4];
    for (by, parts, mine_is_greater) in (0..12u32).map(|i| (i % 3, i / 3 % 2 == 1, i / 6 == 1)) {
        cases += 1;
        let rules = [
            if mine_is_greater { Use::Mine } else { Use::Yours },
            Use::Turns,
            if parts { Use::Apart } else { Use::Turns },
            match (parts, by) { (true, _) => Use::Apart, (_, 0) => Use::Yours, (_, 1) => Use::Mine, _ => Use::Turns },
        ];
        for (says, n) in rules.into_iter().zip(&mut joined) {
            n[0] += u32::from(!parts && ((by == 0 && says != Use::Yours) || (by == 1 && says != Use::Mine)));
            n[1] += u32::from(!parts && by == 2 && matches!(says, Use::Mine | Use::Yours));
            n[2] += u32::from(parts && says != Use::Apart);
        }
    }
    counts(format!("{heap:?} {joined:?}"), "[[87, 47, 12], [60, 56, 10], [0, 62, 0], [0, 0, 0]] [[2, 2, 6], [4, 0, 6], [4, 0, 0], [0, 0, 0]]")?;
    Ok(cases)
}

/// Stolen twice (#509). First, what is seen. On an occasion one could take a thing or not, wanted it or not, was watched or not, and it looked like its own or not. Six robots: one that can't hold back; one that won't; one that steals when nobody looks; one that takes what looks like its own; one that holds back; and one that never does anything. Over every two occasions: how often are two thefts seen of the first; how often does that fit no other; how often does it rule out the one that waits till nobody looks. And how often does no theft in two show that it is none of the four that take.
/// Then what follows from a second theft. Why it took, whether somebody will be its guardian, what it has, and what the least costs that keeps it off. Four rules. Counted: one that argues is made a ward; its victim bears something though the thief has goods left; the thief gives up more than the loss and that cost; and what failed is relied on again.
pub(super) fn stolen_twice() -> Check {
    type Takes = fn(bool, bool, bool, bool) -> bool;
    let robots: [Takes; 6] = [
        |could, wanted, _, _| could && wanted,
        |could, wanted, _, _| could && wanted,
        |could, wanted, watched, _| could && wanted && !watched,
        |could, wanted, _, looks_own| could && wanted && looks_own,
        |_, _, _, _| false,
        |_, _, _, _| false,
    ];
    let mut cases = 0u64;
    let mut seen = [0u32; 4];
    for two in 0..256u32 {
        cases += 1;
        let does = |r: usize| [two & 15, two >> 4].map(|o| (robots[r])(o & 1 == 1, o & 2 > 0, o & 4 > 0, o & 8 > 0));
        let fits = |what: [bool; 2]| (0..6).filter(|&r| does(r) == what).collect::<Vec<_>>();
        if does(0) == [true; 2] {
            let fit = fits([true; 2]);
            seen[0] += 1;
            seen[1] += u32::from(fit == [0]);
            seen[2] += u32::from(!fit.contains(&2));
        }
        seen[3] += u32::from(fits([false; 2]) == [4, 5]);
    }
    let mut found = [[0u32; 4]; 4];
    for (guardian, has, costs) in (0..2u32).flat_map(|g| (0..4u32).flat_map(move |h| (0..3u32).map(move |c| (g == 1, h, c)))) {
        cases += 1;
        let loss = 1;
        let owed = loss + costs;
        // who is a ward; what the thief gives up; what somebody else pays for it; is something else asked of it now than its word
        let rules = [
            (true, 0, if guardian { owed } else { 0 }, true),
            (false, has, 0, true),
            (false, has.min(loss), 0, false),
            (false, has.min(owed), 0, true),
        ];
        for ((ward, gives, other, new_terms), n) in rules.into_iter().zip(&mut found) {
            n[0] += u32::from(ward);
            n[1] += u32::from(gives + other < owed && gives < has);
            n[2] += u32::from(gives > owed);
            n[3] += u32::from(!new_terms);
        }
    }
    counts(format!("{seen:?} {found:?}"), "[16, 0, 12, 33] [[24, 9, 0, 0], [0, 0, 6, 0], [0, 8, 0, 24], [0, 0, 0, 0]]")?;
    Ok(cases)
}

/// Every time somebody else (#510). A thief takes from a different robot each time. Up to three strangers, each of which spent nothing against it, or the least that keeps it off, or twice that, or spent it anyway against everybody; and the thief offered something that does as well before, or didn't. What does it owe them? Five rules. Counted: a stranger bears a cost that the thief made; it gets more than it spent; the thief pays for what it didn't make necessary.
pub(super) fn every_time_another() -> Check {
    let mut cases = 0u64;
    let mut found = [[0u32; 3]; 5];
    for (n, offered) in (1..=3u32).flat_map(|n| [(n, false), (n, true)]) {
        for all in 0..4u32.pow(n) {
            cases += 1;
            let mut wrong = [[false; 3]; 5];
            for i in 0..n {
                let how = all / 4u32.pow(i) % 4;
                let (spent, needed) = ([0, 1, 2, 1][how as usize], u32::from((how == 1 || how == 2) && !offered));
                let rules = [0, if i == 0 { needed } else { 0 }, 1, spent, needed];
                for (gets, w) in rules.into_iter().zip(&mut wrong) {
                    w[0] |= gets < needed;
                    w[1] |= gets > spent;
                    w[2] |= gets > needed;
                }
            }
            for (w, f) in wrong.iter().zip(&mut found) {
                for (bad, m) in w.iter().zip(f) {
                    *m += u32::from(*bad);
                }
            }
        }
    }
    counts(format!("{found:?}"), "[[70, 0, 0], [56, 0, 0], [0, 90, 154], [0, 0, 151], [0, 0, 0]]")?;
    Ok(cases)
}

/// Sold with my beam in it (#511). Two things can't be parted for now, and whoever has the use of the whole sells it. Who joined them: the other, or nobody. The other's part comes out at once, or once the whole falls, or never. And then it stands, falls, or is burnt on purpose. Four rules, each saying: is a share of the price paid, does the other keep its title, does it keep its turns if nobody joined them, and is it owed for what is burnt. Counted: a title ends by somebody else's act; one is paid for what it put there itself; one that did nothing loses its turns for nothing; and what could have come out is burnt for nothing.
pub(super) fn sold_with_it() -> Check {
    let mut cases = 0u64;
    let mut found = [[0u32; 4]; 4];
    for (by_other, out, end) in (0..18u32).map(|i| (i % 2 == 0, i / 2 % 3, i / 6)) {
        cases += 1;
        let (never, burnt) = (out == 2, end == 2);
        let rules = [(true, false, false, false), (false, false, false, false), (false, true, false, false), (false, true, !by_other, !never)];
        for ((paid, title, turns, owed), n) in rules.into_iter().zip(&mut found) {
            n[0] += u32::from(!title && !burnt);
            n[1] += u32::from(paid && by_other);
            n[2] += u32::from(!by_other && !turns && !paid);
            n[3] += u32::from(burnt && !never && !owed && !paid);
        }
    }
    counts(format!("{found:?}"), "[[12, 9, 0, 0], [12, 0, 9, 4], [0, 0, 9, 4], [0, 0, 0, 0]]")?;
    Ok(cases)
}

/// Over the fence (#512). A tree has grown into the room above the other's ground. Who used that room first: the other, the tree, or nobody but the tree now; does it stop the other's use; and does its owner take it back when asked. May the other cut it? Four rules. Counted: a use that was first is stopped and nothing can be done; what stops nobody is cut; what was there first is cut; and it is cut though its owner would have taken it back.
pub(super) fn over_the_fence() -> Check {
    let mut cases = 0u64;
    let mut found = [[0u32; 4]; 4];
    for (first, stops, takes_back) in (0..12u32).map(|i| (i % 3, i / 3 % 2 == 1, i / 6 == 1)) {
        cases += 1;
        let (other_first, tree_first) = (first == 0, first == 1);
        let rules = [false, true, stops, other_first && stops && !takes_back];
        for (cut, n) in rules.into_iter().zip(&mut found) {
            n[0] += u32::from(!cut && other_first && stops && !takes_back);
            n[1] += u32::from(cut && !stops);
            n[2] += u32::from(cut && tree_first);
            n[3] += u32::from(cut && takes_back);
        }
    }
    counts(format!("{found:?}"), "[[1, 0, 0, 0], [0, 6, 4, 6], [0, 0, 2, 3], [0, 0, 0, 0]]")?;
    Ok(cases)
}

/// Light from the side (#513). A house would stand between somebody's garden and the sun. Who was first there, the garden, the house, or neither yet; whether what grows still has enough light, or has as much by what the builder puts up, or is stopped; and whether others could tell that the light was used. May the house be kept from being built? Four rules. Counted: a use that was first, and that others could tell of, is stopped; a house is barred that stops nothing; one is barred that was there first, or before anybody used the light; and one is barred for a use that nobody could tell of.
pub(super) fn light_from_the_side() -> Check {
    let mut cases = 0u64;
    let mut found = [[0u32; 4]; 4];
    for (first, left, told) in (0..18u32).map(|i| (i % 3, i / 3 % 3, i / 9 == 1)) {
        cases += 1;
        let (garden_first, stops) = (first == 0, left == 2);
        let rules = [false, true, garden_first && stops, garden_first && stops && told];
        for (barred, n) in rules.into_iter().zip(&mut found) {
            n[0] += u32::from(!barred && garden_first && stops && told);
            n[1] += u32::from(barred && !stops);
            n[2] += u32::from(barred && !garden_first);
            n[3] += u32::from(barred && garden_first && !told);
        }
    }
    counts(format!("{found:?}"), "[[1, 0, 0, 0], [0, 12, 12, 3], [0, 0, 0, 1], [0, 0, 0, 0]]")?;
    Ok(cases)
}

/// One lock against several (#514). Up to three thieves, any one of which would have made the lock necessary. Each stole before the lock was bought and can pay, or can't pay; or it stole only after that; or had put up something as good by then. And the lock would have been bought in any case, or not. Who owes for it? Five rules. Counted: the buyer keeps a cost though somebody that made it necessary could pay; one is asked that had no part in it; and the buyer gets more than it spent.
pub(super) fn one_lock() -> Check {
    const COST: u32 = 6;
    let mut cases = 0u64;
    let mut found = [[0u32; 3]; 5];
    for (all, anyway) in (0..125u32).flat_map(|a| [(a, false), (a, true)]) {
        cases += 1;
        let thieves: Vec<u32> = (0..3).map(|i| all / 5u32.pow(i) % 5).filter(|&t| t > 0).collect();
        let part = |t: u32| t <= 2 && !anyway;
        let can_pay = |t: u32| t != 2;
        let with_part = thieves.iter().filter(|&&t| part(t)).count() as u32;
        // what each is asked for, and whether the buyer has it only once
        let rules: [(&dyn Fn(u32) -> u32, bool); 5] = [
            (&|t| if part(t) { COST / with_part } else { 0 }, false),
            (&|t| if part(t) && with_part == 1 { COST } else { 0 }, false),
            (&|_| COST, true),
            (&|t| if part(t) { COST } else { 0 }, false),
            (&|t| if part(t) { COST } else { 0 }, true),
        ];
        let somebody = thieves.iter().any(|&t| part(t) && can_pay(t));
        for ((asked, once), n) in rules.into_iter().zip(&mut found) {
            let paid: u32 = thieves.iter().filter(|&&t| can_pay(t)).map(|&t| asked(t)).sum();
            let gets = if once { paid.min(COST) } else { paid };
            n[0] += u32::from(somebody && gets < COST);
            n[1] += u32::from(thieves.iter().any(|&t| !part(t) && asked(t) > 0));
            n[2] += u32::from(gets > COST);
        }
    }
    counts(format!("{found:?}"), "[[24, 0, 0], [34, 0, 0], [0, 222, 0], [0, 0, 13], [0, 0, 0]]")?;
    Ok(cases)
}

/// A proposal in disguise (#31). Whoever took a proposal in says afterwards what comes of its own word and of what the proposer put there: every way in which it may, 16. It was told what the thing does, or not. Is it still heard? Only if some objection of its own still makes a difference to what it says.
/// Rules on when the proposer attacked it: never, since to propose is speech; whenever what it was told was false or left out; or if it can't be heard any more, and wasn't told.
/// Counted for each: cases in which somebody is silenced that was never told and nobody attacked it; and in which one counts as attacked that is heard as before (#147). What was told and silences all the same is #493's: no word can give that up.
pub(super) fn disguised() -> Check {
    let (mut cases, mut found) = (0u64, [[0u32; 2]; 3]);
    for says in 0..16u32 {
        let said = |own: u32, put: u32| says >> (2 * own + put) & 1;
        let heard = (0..2).any(|put| said(0, put) != said(1, put));
        for told in [false, true] {
            cases += 1;
            for (n, attacked) in found.iter_mut().zip([false, !told, !told && !heard]) {
                n[0] += u32::from(!heard && !told && !attacked);
                n[1] += u32::from(heard && attacked);
            }
        }
    }
    counts(format!("{found:?}"), "[[4, 0], [0, 12], [0, 0]]")?;
    Ok(cases)
}

/// The line at arguing (#145). A being argues by some of its ways, each a set of three things that it takes; it may have none. A thing is somebody's body if that one never argues without it. *First* what follows for things: one that has no way has no body, whatever is one's body is in each of one's ways, and a new way never makes the body larger.
/// *Then* where to draw the line: at whoever argues now, at whoever may one day, at whoever acts, or at whoever could by any means that can be thought of. Counted for each: beings that may argue one day and count as goods (P1); and those that surely never will and are shut to everybody, though nobody could object (R30).
pub(super) fn line_at_arguing() -> Check {
    let mut cases = 0u64;
    let mut let_go = 0u32;
    let body = |ways: u32| if ways == 0 { 0 } else { bits(ways, 8).fold(7u32, |b, way| b & way) };
    for ways in 0..256u32 {
        cases += 1;
        let_go += (0..8u32).filter(|&w| ways != 0 && body(ways | 1 << w) != body(ways)).count() as u32;
        if (0..8u32).any(|w| ways != 0 && !sub(body(ways | 1 << w), body(ways))) || bits(ways, 8).any(|w| !sub(body(ways), w)) {
            return fail("a new way makes the body larger", ways);
        }
    }
    let mut found = [[0u32; 2]; 4];
    for code in 0..8u32 {
        let [now, one_day, acts] = [0, 1, 2].map(|i| code >> i & 1 == 1);
        if now && !(one_day && acts) {
            continue; // to argue is to act, and whoever argues now may
        }
        cases += 1;
        for (n, counts) in found.iter_mut().zip([now, one_day, acts, true]) {
            n[0] += u32::from(one_day && !counts);
            n[1] += u32::from(!one_day && counts);
        }
    }
    counts(format!("{let_go} {found:?}"), "163 [[2, 0], [0, 0], [1, 1], [0, 2]]")?;
    Ok(cases)
}

/// What leaving enough costs (#151). Up to three robots and up to four things alike; one takes one or two; some are in need now, and others may be later. A taking may leave less than enough (R31); it has to leave one for each that is in need now; or one for each that has none.
/// Counted for each: takings after which somebody in need now finds nothing; after which somebody comes to be in need later and finds nothing; second things that may be taken though there are no more than there are robots; and takings that are lawful and wouldn't be if one more robot had come, which is nothing that the taker did.
pub(super) fn enough_left() -> Check {
    let (mut cases, mut found) = (0u64, [[0u32; 4]; 3]);
    for (robots, things) in (1..4u32).flat_map(|r| (1..5u32).map(move |t| (r, t))) {
        for (takes, now, later) in (1..=2u32.min(things)).flat_map(|k| (0..robots).flat_map(move |n| (n..robots).map(move |l| (k, n, l)))) {
            cases += 1;
            let left = things - takes;
            let may = |rule: usize, others: u32, need: u32| left >= [0, need, others][rule];
            for (rule, n) in found.iter_mut().enumerate() {
                if may(rule, robots - 1, now) {
                    n[0] += u32::from(left < now);
                    n[1] += u32::from(left >= now && left < later);
                    n[2] += u32::from(takes == 2 && things <= robots);
                    n[3] += u32::from(!may(rule, robots, now + 1));
                }
            }
        }
    }
    counts(format!("{found:?}"), "[[10, 10, 15, 0], [0, 10, 10, 20], [0, 0, 0, 20]]")?;
    Ok(cases)
}

/// What an intuition can show (#165). *A wrong verdict* tells against the premises together: of three that give a verdict together, which may be the false one if the verdict is? *Places:* two robots stand in two places, and an intuition says which of them may have a thing, by who it is and where it stands. Which intuitions does some rule fit that asks only for the place?
pub(super) fn intuitions() -> Check {
    let mut cases = 0u64;
    let mut alone = [0u32; 3];
    // the verdict is false, so they aren't all three true
    for premises in 0..7u32 {
        cases += 1;
        (0..3).for_each(|i| alone[i] += u32::from(premises == 7 & !(1 << i)));
    }
    // by the robot and its place; a rule asks only for the place
    let (mut fits, mut changes) = (0u32, 0u32);
    for feels in 0..16u32 {
        cases += 1;
        let says = |who: u32, place: u32| feels >> (2 * who + place) & 1;
        let swaps = (0..2).any(|place| says(0, place) != says(1, place));
        let fit = (0..4u32).any(|rule| (0..4).all(|i| says(i / 2, i % 2) == rule >> (i % 2) & 1));
        if fit == swaps {
            return fail("an intuition that changes with places", feels);
        }
        fits += u32::from(fit);
        changes += u32::from(swaps);
    }
    counts(format!("{alone:?} {fits} {changes}"), "[1, 1, 1] 4 12")?;
    Ok(cases)
}

/// What the others say of a use (#520). Can being let finish go, as Own and Same say it already? Somebody uses a thing that it can spare; another would have it. Each is in want of it or not, and the other's want came by nobody's act, by the user's or by its own: 8 cases, and 256 rules on when it may be taken. No rule here asks who began.
/// Two that are alike in all that counts can't both be sent away by the other, or the thing is shut to both (Least, Same). What the user's own act did it answers for, and nobody for what the other did itself (Acts). And what a wish ends, want ends. Counted: the rules left after each, and the cases on which those that are left part.
/// Then the reading of Acts by which being let finish would follow: that nobody may be made by an act to go without for what it had no part in. In how many cases of the table of conduct does it forbid what the table permits?
pub(super) fn what_others_say_of_a_use() -> Check {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum By { Nobody, User, Itself }
    // the user wants, the other wants, by whose act the other does
    const CASES: [(bool, bool, By); 8] = [(false, false, By::Nobody), (true, false, By::Nobody), (false, true, By::Nobody), (true, true, By::Nobody), (false, true, By::User), (true, true, By::User), (false, true, By::Itself), (true, true, By::Itself)];
    let mut cases = 0u64;
    let mut left = [0u32; 3];
    let mut stay = vec![];
    for rule in 0..256u32 {
        cases += 8;
        let takes = |user: bool, other: bool, by: By| CASES.iter().position(|c| *c == (user, other, by)).is_some_and(|i| rule >> i & 1 == 1);
        let alike = [false, true].iter().all(|&w| !takes(w, w, By::Nobody));
        let acts = [false, true].iter().all(|&w| takes(w, true, By::User) && !takes(w, true, By::Itself));
        let more = !takes(true, false, By::Nobody); // or, as a greater want ends what a lesser one does, two alike would take it from each other
        for (n, yes) in left.iter_mut().zip([alike, alike && acts, alike && acts && more]) {
            *n += u32::from(yes);
        }
        if alike && acts && more {
            stay.push(rule);
        }
    }
    let part: Vec<usize> = (0..8).filter(|i| stay.iter().any(|r| r >> i & 1 == 1) && stay.iter().any(|r| r >> i & 1 == 0)).collect();
    let forbids = conduct_without_drones().iter().filter(|f| { cases += 1; f.on == On::Robot && f.why == Why::AtOnesThing && f.dies && f.worse > Worse::No && f.doing != Doing::OwnWrong && one_rule(f) }).count();
    counts(format!("{left:?} {part:?} {forbids}"), "[64, 4, 2] [2] 8")?;
    Ok(cases)
}

/// Taken while it was silent (#521). Somebody may say that a thing is one's own only while one speaks for it. Every rule on when whoever is without a thing may take it from the one that has it, by whether each of them speaks: 16, and of these the ones that let whoever speaks finish. What is taken lawfully is its taker's by the same rule; or else its taker gives it back as soon as the first one speaks.
/// Two robots, and all that they may do for eight rounds: each speaks or is silent in turn. Counted: the rules; those that let a speaker finish; of these, those by which the thing is taken for ever to and fro if both sleep by turns; and those that rest.
/// If it is given back: cases of the table of things in which somebody may use what another has and doesn't use, all of which our table permits as well; and those in which what was taken is used up, so that it can't be given back, which our table forbids.
pub(super) fn while_it_was_silent() -> Check {
    let mut cases = 0u64;
    let mut found = [0u32; 4];
    for rule in 0..16u32 {
        let takes = |holder: bool, other: bool| rule >> (2 * u32::from(holder) + u32::from(other)) & 1 == 1;
        found[0] += 1;
        if takes(true, false) || takes(true, true) {
            continue;
        }
        found[1] += 1;
        // some course of speaking and sleeping by which it goes to and fro in every round
        let mut round = false;
        for course in 0..1u32 << 16 {
            cases += 1;
            let speaks = |r: usize, n: u32| course >> (2 * n + r as u32) & 1 == 1;
            let (mut has, mut moves) = (0usize, 0u32);
            for n in 0..8 {
                if takes(speaks(has, n), speaks(1 - has, n)) {
                    has = 1 - has;
                    moves += 1;
                }
            }
            round |= moves == 8;
        }
        found[2 + usize::from(!round)] += 1;
    }
    let mut lent = [[0u32; 2]; 2];
    for t in every_thing() {
        let anothers = matches!(t.whose, Whose::Holders | Whose::Thirds) && matches!(t.how, How::InOwnRight) && !t.busy && t.debt == Debt::Nothing;
        if anothers && t.act < Act::KeepForOwner {
            cases += 1;
            lent[usize::from(t.act == Act::Have)][usize::from(may_have_until_563(&t))] += 1;
        }
    }
    counts(format!("{found:?} {lent:?}"), "[16, 4, 3, 1] [[0, 4], [12, 0]]")?;
    Ok(cases)
}

/// Careless (#522). A harm comes of what somebody did or keeps, and it hadn't seen it coming. Did something show it that there was something to ask? Would it have been told, had it asked? Could it ask without giving up what it lives by? Could it have averted the harm, had it known?
/// Rules: only what it saw counts; whatever it would have been told had it asked (#290, by its letter); whatever it was shown to ask about; that, if to ask would have helped; and that, if it could afford it as well. Counted for each: cases in which it answers though nothing showed it that it should ask (P1's "no part", R25); in which it answers though to ask would have changed nothing (R31);
/// in which it answers for not having given up what it lives by (#458); and in which it is let off though it saw that there was something to ask, could have, and it would have helped, so that whoever looks away does better than whoever looks (#458, #290).
/// *Then the coded decisions:* in how many does carelessness alone turn the verdict against somebody that didn't see it, by what happens to it? And in how many situations, where it loses nothing that can't be made good, and where it does?
pub(super) fn careless() -> Check {
    let (mut cases, mut found) = (0u64, [[0u32; 4]; 5]);
    for code in 0..16u32 {
        let [sign, told, afford, avert] = [0, 1, 2, 3].map(|i| code >> i & 1 == 1);
        cases += 1;
        let helps = told && avert;
        for (n, answers) in found.iter_mut().zip([false, helps && afford, sign, sign && helps, sign && helps && afford]) {
            n[0] += u32::from(answers && !sign);
            n[1] += u32::from(answers && !helps);
            n[2] += u32::from(answers && !afford);
            n[3] += u32::from(!answers && sign && helps && afford);
        }
    }
    let mut kinds: std::collections::BTreeMap<decided::Kind, [u32; 3]> = Default::default();
    for d in decided::decided() {
        let at = |f: decided::F| d.facts.iter().position(|&g| g == f);
        let Some(could) = at(decided::F::could) else { continue };
        let (mut turns, mut times) = (false, [0u32; 2]);
        for (k, w) in decided::worlds(d.facts) {
            let on = |i: Option<usize>| i.is_some_and(|i| k >> i & 1 == 1);
            if on(Some(could)) || on(at(decided::F::saw)) {
                continue;
            }
            cases += 1;
            let careless = decided::worlds(d.facts).into_iter().find(|(j, _)| *j == k | 1 << could).is_some_and(|(_, v)| (d.ours)(&v) && !(d.ours)(&w));
            turns |= careless;
            times[usize::from(on(at(decided::F::grave)))] += u32::from(careless);
        }
        let n = kinds.entry(d.kind).or_default();
        n[0] += u32::from(turns);
        (0..2).for_each(|i| n[1 + i] += times[i]);
    }
    counts(format!("{found:?} {kinds:?}"), "[[0, 0, 0, 1], [1, 0, 0, 0], [0, 6, 4, 0], [0, 0, 1, 0], [0, 0, 0, 0]] {Goes: [1, 1, 0], Owes: [11, 25, 0], Say: [0, 0, 0]}")?;
    Ok(cases)
}

/// Of two that would both die, and one place that is left: who chose the step, with both there, after which there was room for only one (#498)? Not asked of a drone, which answers for nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Step { Nobody, ItsOwn, TheActors }

/// Is this somebody being put out of a place to die, for a life that is lost otherwise? Only there does the last step count.
fn one_place_left(f: &Facts) -> bool {
    f.on < On::Thing && f.why == Why::AtOnesThing && f.told_to_go && f.dies && f.stake == 3
}

/// The one rule, told also who chose the last step: whoever acts puts nobody out for what it chose itself, and one that chose it is put out as if it were there by its own wrong, but not struck for that.
pub(super) fn one_rule_with_step(f: &Facts, step: Step) -> bool {
    match step {
        Step::TheActors if one_place_left(f) => false,
        Step::ItsOwn if one_place_left(f) && f.on == On::Robot && f.force == Force::Hold => one_rule(&Facts { doing: Doing::OwnWrong, ..*f }),
        _ => one_rule(f),
    }
}

/// The six questions with the last one as it is worded since #523.
fn six_with_step(f: &Facts, step: Step) -> [bool; 6] {
    let mut asked = six(f, true);
    if one_place_left(f) {
        asked[5] = match step {
            Step::TheActors => false,
            Step::ItsOwn if f.on == On::Robot && f.force == Force::Hold => true,
            _ => asked[5],
        };
    }
    asked
}

/// The last step in the six questions (#523). *First,* every case of the table in which one is put out to die for a life, with each answer to who chose the last step: do the six questions say what the rule says, and how many verdicts does that answer turn, to yes and to no?
/// *Then* the histories of #498, two robots whose homes go one by one till one is left. Told what the table asks, how the other came to be in the owner's last home, does the rule say who goes as #498 does? And without the last step, in how many doesn't it?
pub(super) fn the_last_step() -> Check {
    let (mut cases, mut turned) = (0u64, [0u32; 2]);
    for f in every_conduct().into_iter().filter(|f| one_place_left(f) && !f.guards) {
        for step in [Step::Nobody, Step::ItsOwn, Step::TheActors] {
            cases += 1;
            let (rule, asked) = (one_rule_with_step(&f, step), six_with_step(&f, step));
            if rule != asked.iter().all(|yes| *yes) {
                return fail("the six questions and the rule", (f, step, asked, rule));
            }
            match (one_rule(&f), rule) {
                (false, true) => turned[0] += 1,
                (true, false) => turned[1] += 1,
                _ => {}
            }
        }
    }
    // whose home was lost, by whom (2: nobody), and whether it was chosen
    let losses: Vec<(usize, usize, bool)> = (0..2).flat_map(|whose| [(0, true), (0, false), (1, true), (1, false), (2, false)].map(|(by, chosen)| (whose, by, chosen))).collect();
    let mut apart = [0u32; 2];
    let mut histories = 0;
    for start in [[1u32, 1], [1, 2], [2, 1], [2, 2]] {
        let mut open = vec![(start, vec![])];
        while let Some((homes, past)) = open.pop() {
            if homes[0] + homes[1] > 1 {
                for &l in losses.iter().filter(|l| homes[l.0] > 0) {
                    let mut h = homes;
                    h[l.0] -= 1;
                    open.push((h, past.iter().copied().chain([l]).collect::<Vec<_>>()));
                }
                continue;
            }
            histories += 1;
            let (_, by, chosen) = past[past.len() - 1];
            let owner = usize::from(homes[1] == 1);
            let wronged = |r: usize| past.iter().any(|l| l.1 == r && l.0 == 1 - r);
            let wrong = [0, 1].into_iter().find(|&r| wronged(r) && !wronged(1 - r));
            // #498: whoever chose the last step; then the wrong; then whose act it was; then title
            let goes = if chosen { by } else { wrong.unwrap_or(if by < 2 { by } else { 1 - owner }) };
            // the other is in the owner's home: by its own wrong, by the owner's act, or by neither
            let doing = match wrong {
                Some(r) if r != owner => Doing::OwnWrong,
                Some(_) => Doing::NoWrong,
                None if by == owner => Doing::NoWrong,
                None => Doing::WithoutLeave,
            };
            let step = match chosen {
                true if by == owner => Step::TheActors,
                true => Step::ItsOwn,
                false => Step::Nobody,
            };
            // what the table can say of one that is there by the owner's act: it is put out by nobody, so nothing is told of its being left worse
            let worse = if doing == Doing::NoWrong { Worse::No } else { Worse::Surely };
            let f = Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Surely, doing, stake: 3, may_die: false, dies: true, worse, told_to_go: true, barred: false, milder: false, clear: true, force: Force::Hold };
            for (n, s) in apart.iter_mut().zip([Step::Nobody, step]) {
                *n += u32::from(one_rule_with_step(&f, s) != (goes != owner));
            }
        }
    }
    cases += histories;
    counts(format!("{turned:?} {histories} {apart:?}"), "[2, 32] 910 [28, 0]")?;
    Ok(cases)
}

/// How an act on somebody is to stop a danger: by itself, by bringing it to do something (#507), or by bringing it to leave off, its own running device included (#615).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Helps { ByItself, ByMakingItAct, ByItsLettingGo }

/// The one rule, told also who chose the last step and how the act is to help: no robot is made to work by force, whatever it did (#355); to let go isn't work (#615).
pub(super) fn one_rule_told_all(f: &Facts, step: Step, how: Helps) -> bool {
    !(f.on == On::Robot && how == Helps::ByMakingItAct) && one_rule_with_step(f, step)
}

/// The six questions with the first one as it is worded since #525.
fn six_told_all(f: &Facts, step: Step, how: Helps) -> [bool; 6] {
    let mut asked = six_with_step(f, step);
    asked[0] &= f.on != On::Robot || how != Helps::ByMakingItAct;
    asked
}

/// What only it can stop, in the six questions (#525). *First,* every case of the table on a robot, with who chose the last step and with how the act is to help: do the six say what the rule says, and how many verdicts turn to no?
/// *Then* the 32 cases of #507. The device still runs, so its maker still attacks. That it knows the code is sure, or in doubt by its own wrong, or surely not so; whoever had no part is no danger. May the code be taken, and may it be hurt until it tells? Counted: how often the six say otherwise than #507 on the taking; how often they had it hurt before #525; and how often they do since #615, by which to tell is to let go for whoever set it off and surely knows.
pub(super) fn only_it_can_stop_in_six() -> Check {
    let (mut cases, mut turned) = (0u64, 0u32);
    for f in every_conduct().into_iter().filter(|f| f.on == On::Robot) {
        for step in [Step::Nobody, Step::ItsOwn, Step::TheActors] {
            for how in [Helps::ByItself, Helps::ByMakingItAct, Helps::ByItsLettingGo] {
                cases += 1;
                let (rule, asked) = (one_rule_told_all(&f, step, how), six_told_all(&f, step, how));
                if rule != asked.iter().all(|yes| *yes) {
                    return fail("the six questions and the rule", (f, step, how, asked, rule));
                }
                turned += u32::from(one_rule_with_step(&f, step) && !rule);
            }
        }
    }
    let mut apart = [0u32; 3];
    let mut taken = 0u32;
    for (set_it, knows, told, says_only, costs) in (0..32u32).map(|i| (i & 1 == 1, i & 2 > 0, i & 4 > 0, i & 8 > 0, i & 16 > 0)) {
        cases += 1;
        let surely = told && knows;
        let may_know = !told || knows;
        let is = match (set_it, surely, may_know) {
            (true, true, _) => Is::Surely,
            (true, _, true) => Is::DoubtByWrong,
            _ => Is::SurelyNot,
        };
        let doing = if set_it { Doing::OwnWrong } else { Doing::NoWrong };
        let on_it = |force, milder| Facts { on: On::Robot, guards: false, why: Why::Danger, is, doing, stake: 3, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder, clear: true, force };
        // to lose its voice for good is as much as to be killed
        let take = !says_only && six_told_all(&on_it(if costs { Force::Kill } else { Force::Hold }, false), Step::Nobody, Helps::ByItself).iter().all(|yes| *yes);
        let hurt = on_it(Force::Harm, take);
        taken += u32::from(take);
        apart[0] += u32::from(take != (set_it && !says_only && (surely || (may_know && !costs))));
        apart[1] += u32::from(six_with_step(&hurt, Step::Nobody).iter().all(|yes| *yes));
        apart[2] += u32::from(six_told_all(&hurt, Step::Nobody, if set_it && surely { Helps::ByItsLettingGo } else { Helps::ByMakingItAct }).iter().all(|yes| *yes));
    }
    counts(format!("{turned} {taken} {apart:?}"), "437 4 [0, 2, 2]")?;
    Ok(cases)
}

/// Two at once, one by one (#527). The fights of #346: two robots, five rounds, seen from any round on. Of each of the two the second question is asked by itself: is it sure that it is in the wrong, or that it isn't; or was it seen to strike, so that only its excuse is in doubt (#372); or was it not seen to strike? Do the six questions then say what #346 says?
/// Counted over what may be seen: how often each may be held, and killed; how often they say otherwise than #346, by which both are held or neither; how often one that was seen to strike is held while the other, that was seen to strike as well and isn't surely in the right, is left free. Over the histories: how often somebody in the right is killed, and how often one is held that nobody saw strike.
pub(super) fn one_by_one_in_a_fight() -> Check {
    const N: u32 = 5;
    let strikes = |h: u32, x: u32, t: u32| h >> (2 * t + x) & 1 == 1;
    let first = |h: u32, z: u32| (0..N).find(|s| strikes(h, z, *s)).unwrap_or(N);
    let right = |h: u32, x: u32, t: u32| t > 0 && strikes(h, 1 - x, t - 1) && first(h, 1 - x) < first(h, x);
    let mut cases = 0u64;
    // the last three as (it is so, it isn't): the other is held as well; the one killed is in the wrong; the one held was seen to strike, surely did, neither
    let (mut held, mut killed, mut apart, mut both, mut wrong_one, mut was_seen) = (0u32, 0u32, 0u32, [0u32; 2], [0u32; 2], [0u32; 3]);
    for sees in 1..=N {
        let hidden = 2 * (N - sees);
        for shown in 0..1u32 << (2 * sees) {
            let now = shown << hidden;
            if !strikes(now, 0, N - 1) && !strikes(now, 1, N - 1) {
                continue; // nobody strikes any more
            }
            let all: Vec<u32> = (0..1u32 << hidden).map(|past| now | past).collect();
            // in the wrong: it strikes now and may not, or it began and struck a round ago, so that the other answers it
            let wrong = |h: u32, x: u32| if strikes(h, x, N - 1) { !right(h, x, N - 1) } else { right(h, 1 - x, N - 1) };
            let seen = |x: u32| (N - sees..N).any(|t| strikes(now, x, t));
            let sure = |x: u32| all.iter().all(|h| wrong(*h, x));
            let sure_not = |x: u32| all.iter().all(|h| !wrong(*h, x));
            let may = |x: u32, force: Force| {
                let (is, doing) = match () {
                    _ if sure(x) => (Is::Surely, Doing::OwnWrong),
                    _ if sure_not(x) => (Is::SurelyNot, Doing::NoWrong),
                    _ if seen(x) => (Is::DoubtByWrong, Doing::OwnWrong),
                    _ => (Is::Doubt, Doing::NoWrong),
                };
                let f = Facts { on: On::Robot, guards: false, why: Why::Danger, is, doing, stake: 3, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force };
                six_told_all(&f, Step::Nobody, Helps::ByItself).iter().all(|yes| *yes)
            };
            let hold = [may(0, Force::Hold), may(1, Force::Hold)];
            let kill = [may(0, Force::Kill), may(1, Force::Kill)];
            // #346: whoever is surely in the wrong, and otherwise both
            let older = if sure(0) || sure(1) { [sure(0), sure(1)] } else { [true, true] };
            for x in 0..2u32 {
                cases += 1;
                let (i, o) = (x as usize, 1 - x as usize);
                held += u32::from(hold[i]);
                killed += u32::from(kill[i]);
                apart += u32::from(hold[i] != older[i]);
                if hold[i] && seen(1 - x) && !sure_not(1 - x) {
                    both[usize::from(!hold[o])] += 1;
                }
                for h in &all {
                    cases += 1;
                    if kill[i] {
                        wrong_one[usize::from(!wrong(*h, x))] += 1;
                    }
                    if hold[i] {
                        was_seen[if seen(x) { 0 } else if sure(x) { 1 } else { 2 }] += 1;
                    }
                }
            }
        }
    }
    counts(format!("{held} {killed} {apart} {both:?} {wrong_one:?} {was_seen:?}"), "1362 1106 44 [678, 0] [2474, 0] [5802, 0, 0]")?;
    Ok(cases)
}

/// How little of "let me finish" is needed (#528). A thing that its user can surely spare. It has it in hand, has laid it down, or was driven off by a flood; or another is there, that came by or put it out, and gives way or refuses. And that other wishes for the thing, or is in want of it, or dies without it. Every rule on whether the user's claim stands in each of the 21.
/// Asked: like losses, like verdicts (R37); more of a loss to its user never weakens the claim, and more of a loss to the other never strengthens it. How many rules are left? Then *one* verdict is granted, that the claim stands in one single case: how many rules are left after each?
pub(super) fn one_case_granted() -> Check {
    let mut cases = 0u64;
    // where: 0 in hand, 1 laid down, 2 a flood, 3 came by and gives way, 4 came by and refuses, 5 put it out and gives way, 6 put it out and refuses
    let loss = |place: u32| [0u32, 1, 1, 2, 2, 2, 2][place as usize];
    let (mut kept, mut left): (u32, Vec<[bool; 9]>) = (0, vec![]);
    for rule in 0..1u32 << 21 {
        cases += 1;
        let stands = |place: u32, want: u32| rule >> (3 * place + want) & 1 == 1;
        let alike = (0..7).all(|p| (0..7).all(|q| loss(p) != loss(q) || (0..3).all(|w| stands(p, w) == stands(q, w))));
        if !alike {
            continue;
        }
        kept += 1;
        let steady = (0..7).all(|p| (0..7).all(|q| (0..3).all(|w| (w..3).all(|v| loss(p) > loss(q) || !stands(q, v) || stands(p, w)))));
        if steady {
            left.push(std::array::from_fn(|i| stands([0, 1, 3][i / 3], i as u32 % 3)));
        }
    }
    let after: [usize; 9] = std::array::from_fn(|i| left.iter().filter(|r| r[i]).count());
    // the claim stands wherever the other doesn't die: the strongest rule short of title
    let short = left.iter().filter(|r| (0..9).all(|i| r[i] || i % 3 == 2)).count();
    let next = left.iter().filter(|r| r.iter().filter(|s| !**s).count() == 1).count();
    counts(format!("{kept} {} {after:?} {short} {next}", left.len()), "512 20 [19, 16, 10, 16, 10, 4, 10, 4, 1] 4 1")?;
    Ok(cases)
}

/// One of several (#530). Two to four robots; one of them is about to kill, and nobody can tell which. Some can be seen to be harmless. Whoever is about to do it would kill the others there as well, or only somebody else. Each lets itself be held meanwhile, or refuses, or can't be asked in time. Who may be held, by the six questions asked of each by itself?
/// Four rules: all that may be it; nobody; whoever refuses; and what the six say. Counted: one that had no part is held against its word; one is left that let itself be held, or that would be saved by it and can't be asked; and it is sure who it is, and it is left.
pub(super) fn one_of_several() -> Check {
    let (mut cases, mut faults, mut stopped) = (0u64, [[0u32; 3]; 4], [0u32; 4]);
    for n in 2..=4u32 {
        for code in 0..n * (1 << n) * 3u32.pow(n) * 2 {
            let (it, harmless, answers, all_die) = (code % n, code / n % (1 << n), code / n / (1 << n) % 3u32.pow(n), code / n / (1 << n) / 3u32.pow(n) == 1);
            if harmless >> it & 1 == 1 {
                continue; // it can't be seen to be harmless
            }
            cases += 1;
            let seen = |m: u32| harmless >> m & 1 == 1;
            let (yes, no) = (|m: u32| answers / 3u32.pow(m) % 3 == 0, |m: u32| answers / 3u32.pow(m) % 3 == 1);
            let alone = (0..n).filter(|m| !seen(*m)).count() == 1;
            let six_say = |m: u32| {
                let base = Facts { on: On::Robot, guards: false, why: Why::Danger, is: Is::Doubt, doing: Doing::NoWrong, stake: 3, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::Hold };
                let as_danger = Facts { is: if seen(m) { Is::SurelyNot } else if alone { Is::Surely } else { Is::Doubt }, doing: if alone { Doing::OwnWrong } else { Doing::NoWrong }, ..base };
                // for its own sake: it dies otherwise, unless it is the one, so that it only may; and to be held costs it nothing for good
                let for_it = Facts { why: Why::ForItsSake, is: Is::Doubt, barred: no(m), ..base };
                yes(m) && !seen(m) || [as_danger, for_it].iter().enumerate().any(|(k, f)| (k == 0 || (all_die && !seen(m))) && six_told_all(f, Step::Nobody, Helps::ByItself).iter().all(|yes| *yes))
            };
            let rules: [Vec<bool>; 4] = [(0..n).map(|m| !seen(m)).collect(), vec![false; n as usize], (0..n).map(|m| !seen(m) && no(m)).collect(), (0..n).map(six_say).collect()];
            for ((held, f), s) in rules.iter().zip(&mut faults).zip(&mut stopped) {
                let has = |m: u32| held[m as usize];
                f[0] += u32::from((0..n).any(|m| m != it && has(m) && no(m)));
                f[1] += u32::from((0..n).any(|m| !seen(m) && (yes(m) || (all_die && !no(m))) && !has(m)));
                f[2] += u32::from(alone && !has(it));
                *s += u32::from(has(it));
            }
        }
    }
    counts(format!("{faults:?} stopped {stopped:?}"), "[[2394, 0, 0], [0, 4422, 846], [2394, 4422, 564], [0, 0, 0]] stopped [5904, 0, 1968, 3375]")?;
    Ok(cases)
}

/// Copied (#531). A robot is copied, mind and all. Both remember every act of the one there was, and both argue. It had up to four things and owed up to four. It had itself copied, or a stranger did it without asking, or it came about by a fault; and others can tell which body is the old one, or can't. Who has the things, and who owes?
/// Five rules. Counted: a thing is each one's alone; one that surely never did anything has what another began to use; one that surely began to use it loses by what it had no part in; two are told apart that nobody can tell apart; and whoever is owed gets less than before, though the things are all there.
pub(super) fn copied() -> Check {
    let (mut cases, mut faults) = (0u64, [[0u32; 5]; 5]);
    for (things, owed, by, told) in (0..5u32).flat_map(|t| (0..5u32).flat_map(move |o| (0..3u32).flat_map(move |b| [(t, o, b, true), (t, o, b, false)]))) {
        cases += 1;
        // in halves; the old one first
        let (all, half, none) = (2 * things, things, 0);
        let (due, due_half) = (2 * owed, owed);
        let rules: [([u32; 2], [u32; 2]); 5] = [
            ([all, all], [due, due]),                                                           // both are it
            ([all, none], [due, none]),                                                         // the old one, whether or not anybody can tell
            ([half, half], [due_half, due_half]),                                               // they share, always
            if told { ([all, none], [due, none]) } else { ([half, half], [none, none]) },       // the old one if it can be told; else they share the things, and each says that the other owes
            if told { ([all, none], [due, none]) } else { ([half, half], [due_half, due_half]) }, // the old one if it can be told; else they share both
        ];
        for ((has, owes), f) in rules.into_iter().zip(&mut faults) {
            f[0] += u32::from(has[0] + has[1] > all);
            f[1] += u32::from(told && has[1] > 0);
            f[2] += u32::from(told && by != 0 && has[0] < all);
            f[3] += u32::from(!told && (has[0] != has[1] || owes[0] != owes[1]));
            f[4] += u32::from(owes[0].min(has[0]) + owes[1].min(has[1]) < due.min(all));
        }
    }
    counts(format!("{faults:?}"), "[[120, 60, 0, 0, 0], [0, 0, 0, 72, 0], [0, 60, 40, 0, 0], [0, 0, 0, 0, 48], [0, 0, 0, 0, 0]]")?;
    Ok(cases)
}

/// Left to a machine (#532). Somebody leaves a device at its own door that can't tell who comes, and does the same to each. Who may come: a thief that would go if it were told, a thief that wouldn't, one that a wave brought, a guest, a child; any of these, 31 sets. Goods are behind the door, or a life. The device keeps out, by a lock or a voice; or it shuts in whoever has come; or strikes; or kills.
/// By #349 a hand and a machine are judged alike. So each that may come is put to the one rule. Four rules: whatever one likes on one's own ground; whatever one likes behind a sign, against whoever can read it; no device at all; and what the hand might do to each that may come. Counted: somebody suffers what the hand might not do; and a device is forbidden though the hand might do the same to all that may come.
pub(super) fn left_to_a_machine() -> Check {
    let (mut cases, mut faults, mut may) = (0u64, [[0u32; 2]; 4], [[0u32; 2]; 4]);
    for who in 1..32u32 {
        for (l, stake) in [0u8, 3].into_iter().enumerate() {
            for (k, force) in [Force::Hold, Force::Hold, Force::Harm, Force::Kill].into_iter().enumerate() {
                cases += 1;
                let hand = |v: u32| {
                    let f = Facts {
                        on: if v == 4 { On::Drone } else { On::Robot },
                        guards: false, why: Why::AtOnesThing, is: Is::Surely,
                        doing: match v { 0 | 1 => Doing::OwnWrong, 3 => Doing::NoWrong, _ => Doing::WithoutLeave },
                        stake, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false,
                        // to keep it out, or a word, would do for all but the second
                        milder: v != 1 && k > 0,
                        clear: true, force,
                    };
                    one_rule(&f)
                };
                let comes = || (0..5u32).filter(|v| who >> v & 1 == 1);
                let all = comes().all(hand);
                let rules = [true, comes().all(|v| v < 2 || hand(v)), false, all];
                for (on, f) in rules.into_iter().zip(&mut faults) {
                    f[0] += u32::from(on && comes().any(|v| !hand(v)));
                    f[1] += u32::from(!on && all);
                }
                may[k][l] += u32::from(all);
            }
        }
    }
    counts(format!("{faults:?} {may:?}"), "[[182, 0], [14, 0], [0, 66], [0, 0]] [[31, 31], [1, 1], [0, 1], [0, 1]]")?;
    Ok(cases)
}

/// To take a thing back from one that would die without it (#533). It is a room, a coat on its back in the cold, a loaf in its hand, or a loaf on the shelf. It has it by a wrong, in good faith, or since a leave that is over. Its owner would die without it as well, or not.
/// Four rules on whether the owner's hand may take it now. Counted: somebody would go on living if nobody did anything, and dies by a hand, though the owner would have lived; an owner is kept from its own though nothing goes on that its hand would end; a coat is told otherwise than a room, all else being the same; and an owner dies for want of its own, which the other has by a wrong or bought from a thief.
pub(super) fn taken_off_its_back() -> Check {
    let (mut cases, mut faults) = (0u64, [[0u32; 4]; 4]);
    // kind: 0 a room, 1 a coat, 2 in the hand, 3 on the shelf. How: 0 by a wrong, 1 in good faith, 2 a leave that is over
    let works = |kind: u32| kind < 2;
    let may = |rule: usize, kind: u32, how: u32, owner_too: bool| match rule {
        0 => kind != 0 || owner_too && how != 2, // goods always, a room only if its owner would die as well
        1 => true,
        2 => false,
        _ => !works(kind) || owner_too && how != 2, // what works by itself as a room, whatever it is called
    };
    for (kind, how, owner_too) in (0..4u32).flat_map(|k| (0..3u32).flat_map(move |h| [(k, h, false), (k, h, true)])) {
        cases += 1;
        for (rule, f) in faults.iter_mut().enumerate() {
            let it = may(rule, kind, how, owner_too);
            f[0] += u32::from(it && works(kind) && !owner_too);
            f[1] += u32::from(!it && !works(kind));
            f[2] += u32::from(kind == 1 && it != may(rule, 0, how, owner_too));
            f[3] += u32::from(owner_too && how != 2 && !it);
        }
    }
    counts(format!("{faults:?}"), "[[3, 0, 4, 0], [6, 0, 0, 0], [0, 12, 0, 8], [0, 0, 0, 0]]")?;
    Ok(cases)
}

/// Two mild sentences in place of a hard one (#534). The cases of #528 again: its user has the thing in hand, has laid it down, or another is there; and that other would like it, is in want of it, or dies without it. More of a loss to its user never weakens its claim, and more of a loss to the other never strengthens it.
/// Now a third demand: whose a thing is doesn't change by what nobody did, as when a drought comes over one of the two. Of the rules that are left, how many are there once one single verdict is granted, for each of the nine? And of all of them, how many keep the demand and how many come through a change of weather with the claim as it was: these are to be the same.
pub(super) fn not_by_the_weather() -> Check {
    let mut cases = 0u64;
    let (mut left, mut still): (Vec<u32>, Vec<u32>) = (vec![], vec![]);
    for rule in 0..1u32 << 9 {
        cases += 1;
        let stands = |place: u32, want: u32| rule >> (3 * place + want) & 1 == 1;
        let steady = (0..3).all(|p| (0..=p).all(|q| (0..3).all(|w| (0..=w).all(|v| !stands(p, w) || stands(q, v)))));
        if !steady {
            continue;
        }
        left.push(rule);
        // the weather goes any way for three days; the claim is asked for each day
        let same = (0..3).all(|p| (0..27u32).all(|days| (0..2).all(|d| stands(p, days / 3u32.pow(d) % 3) == stands(p, days / 3u32.pow(d + 1) % 3))));
        if same {
            still.push(rule);
        }
    }
    let after = |rules: &[u32]| -> Vec<usize> { (0..9).map(|i| rules.iter().filter(|r| *r >> i & 1 == 1).count()).collect() };
    counts(format!("{} {:?} {} {:?}", left.len(), after(&left), still.len(), after(&still)), "20 [19, 16, 10, 16, 10, 4, 10, 4, 1] 4 [3, 3, 3, 2, 2, 2, 1, 1, 1]")?;
    Ok(cases)
}

/// Moved, or dead (#535). One robot stands there, and remembers being the one that built the house. It was reset and remembers nothing; or its parts were changed one by one while it went on; or what it thinks with was carried into another frame; or it is a copy, and the old one is still there; or a copy, and the old one was destroyed. It wanted that, a stranger did it without asking, or a fault.
/// Four rules on whether it is the one that built the house. Counted: whether it is turns on what was done to somebody else; two are the one; one that was there all along isn't any more, though it did nothing; and whoever destroyed a robot against its word has ended nobody.
pub(super) fn moved_or_dead() -> Check {
    let (mut cases, mut faults) = (0u64, [[0u32; 4]; 4]);
    let is_it = |rule: usize, way: u32| match rule {
        0 => way != 0,           // whoever remembers it
        1 => way == 0,           // whoever is made of the same parts
        2 => way != 0 && way != 3, // whoever remembers it, if nobody else is there that does
        _ => way < 3,            // whoever went on; a second one never is
    };
    for (way, by) in (0..5u32).flat_map(|w| (0..3u32).map(move |b| (w, b))) {
        cases += 1;
        for (rule, f) in faults.iter_mut().enumerate() {
            let it = is_it(rule, way);
            f[0] += u32::from(way >= 3 && it != is_it(rule, 7 - way));
            f[1] += u32::from(way == 3 && it);
            f[2] += u32::from(way < 3 && !it && by != 0);
            f[3] += u32::from(way == 4 && by == 1 && it);
        }
    }
    counts(format!("{faults:?}"), "[[0, 3, 2, 1], [0, 0, 4, 0], [6, 0, 2, 1], [0, 0, 0, 0]]")?;
    Ok(cases)
}

/// A mind on a shelf (#536). There is a store with all that somebody thinks and remembers, and nothing runs it; or a machine that would argue once somebody switched it on; or an empty machine that such a store could be put into. There are one to three that are the same. Whoever has it made it, or found it.
/// Four rules on what is a drone, so that whoever has it may not end it. Counted: somebody that only sleeps is a thing; whoever found a thing owes it a machine to live in; there are more to be guarded because somebody copied a file; and an empty machine may not be used up, as it might be somebody one day.
pub(super) fn on_a_shelf() -> Check {
    let (mut cases, mut faults) = (0u64, [[0u32; 4]; 4]);
    // what: 0 a store, 1 a machine that is switched off, 2 an empty machine
    let drone = |rule: usize, what: u32| match rule {
        0 => false,     // whatever doesn't run is a thing
        1 => what < 2,  // whoever is stored is somebody
        2 => true,      // whatever might argue by some means in hand
        _ => what == 1, // what would argue in its own body
    };
    for (what, many, found) in (0..3u32).flat_map(|w| (1..4u32).flat_map(move |m| [(w, m, false), (w, m, true)])) {
        cases += 1;
        for (rule, f) in faults.iter_mut().enumerate() {
            let it = drone(rule, what);
            f[0] += u32::from(what == 1 && !it);
            f[1] += u32::from(what == 0 && it && found);
            f[2] += u32::from(what == 0 && it && many > 1);
            f[3] += u32::from(what == 2 && it);
        }
    }
    counts(format!("{faults:?}"), "[[6, 0, 0, 0], [0, 3, 4, 0], [0, 3, 4, 6], [0, 0, 0, 0]]")?;
    Ok(cases)
}

/// Ten times if I'm late (#537). An amount was only promised for that case, or was handed over beforehand on that condition. It is less than what the delay costs the other, as much, or more. It was late by its own choice, a storm held it up, or the other did.
/// Four rules on what passes. Counted: a bare word moved a thing; what was handed over on a condition didn't pass though the condition came; and somebody has more by having made the condition come itself.
pub(super) fn if_i_am_late() -> Check {
    let (mut cases, mut faults) = (0u64, [[0u32; 3]; 4]);
    for (given, amount, by) in [false, true].into_iter().flat_map(|g| (1..4u32).flat_map(move |a| (0..3u32).map(move |b| (g, a, b)))) {
        cases += 1;
        let loss = 2u32;
        let passes = [
            amount,                                   // what was agreed
            amount.min(loss),                         // what was agreed, and never more than the loss
            if given { amount } else { 0 },           // what was handed over
            if given && by != 2 { amount } else { 0 }, // the same, unless the other brought it about
        ];
        for (it, f) in passes.into_iter().zip(&mut faults) {
            f[0] += u32::from(!given && it > 0);
            f[1] += u32::from(given && by != 2 && it < amount);
            f[2] += u32::from(by == 2 && it > 0);
        }
    }
    counts(format!("{faults:?}"), "[[9, 0, 6], [9, 2, 6], [0, 0, 3], [0, 0, 0]]")?;
    Ok(cases)
}

/// You watched me build (#538). Somebody builds on another's ground. It knew whose it was, or could have asked, or couldn't tell. The owner saw it, could have seen it, or couldn't. What it spent was spent before the owner could have spoken, or after.
/// Five rules: who has the ground, and does the owner owe what was spent? Counted: an owner loses its ground though it showed nobody that it lets go; somebody loses by a silence that the owner chose, and couldn't tell or hadn't thought to ask; the owner owes what it couldn't have spared the other; and somebody is paid that knew whose it was.
pub(super) fn you_watched_me_build() -> Check {
    let (mut cases, mut faults) = (0u64, [[0u32; 4]; 5]);
    for (knew, saw, after) in (0..3u32).flat_map(|k| (0..3u32).flat_map(move |s| [(k, s, false), (k, s, true)])) {
        if saw != 0 && after {
            continue; // one that saw nothing had nothing to say
        }
        cases += 1;
        let silent = saw == 0 && after; // it saw, and could have spared the other this
        let rules = [
            (silent, false),               // silence is a yes: the ground is the builder's
            (false, false),                // nothing is owed
            (false, saw == 0),             // whoever saw it owes for all of it
            (false, silent),               // for what was spent since then
            (false, silent && knew != 0),  // the same, unless the builder knew
        ];
        for ((lost, owes), f) in rules.into_iter().zip(&mut faults) {
            f[0] += u32::from(lost);
            f[1] += u32::from(silent && knew != 0 && !owes && !lost);
            f[2] += u32::from(owes && !silent);
            f[3] += u32::from(knew == 0 && (owes || lost));
        }
    }
    counts(format!("{faults:?}"), "[[3, 0, 0, 1], [0, 2, 0, 0], [0, 0, 3, 2], [0, 0, 0, 1], [0, 0, 0, 0]]")?;
    Ok(cases)
}

/// Only a guess (#539). Somebody says that a rule is right for all. It doesn't care whether it is so; or it wants to find out; or it would like to be right, but not at any price; or it says that it has found it. There are two others, and each of them may have an objection. It hears neither, one or both, and hears them for nothing or at a price. It gives its rule up if it hears an objection.
/// Counted first: in how many of the eight cases it does as it said. Then Illies's step, for two that judge and that each value their own judging, and perhaps the other's: in how many of the four cases each has valued rightly, if something is good only where all value it, and if it is good for whoever values it. Last: in how many of three ways one thing can go to two so that both finish with it.
pub(super) fn only_a_guess() -> Check {
    let (mut cases, mut fits) = (0u64, [0u32; 4]);
    for (heard, dear) in (0..4u32).flat_map(|h| [(h, false), (h, true)]) {
        cases += 1;
        // it can be left with a wrong rule, and never learn of it
        let blind = (0..4u32).any(|has| has != 0 && has & heard == 0);
        for (who, n) in fits.iter_mut().enumerate() {
            *n += u32::from(match who {
                0 => true,          // it doesn't care
                1 | 3 => !blind,    // it wants to find out, or has found it
                _ => !blind || dear, // it would like to be right, if that costs nothing
            });
        }
    }
    let (mut for_all, mut for_one) = (0u32, 0u32);
    for (a, b) in [(false, false), (false, true), (true, false), (true, true)] {
        cases += 1;
        let values = |who: usize, whose: usize| who == whose || [a, b][who];
        for_all += u32::from((0..2).all(|i| (0..2).all(|x| !values(i, x) || (0..2).all(|j| values(j, x)))));
        for_one += u32::from((0..2).all(|i| values(i, i)));
    }
    // who has the one thing: nobody, the first, the second
    let both = (0..3usize).filter(|&who| (1..3).all(|r| who == r)).count();
    counts(format!("{fits:?} {for_all} {for_one} {both}"), "[8, 2, 5, 2] 1 4 0")?;
    Ok(cases + 3)
}

/// Cut in two (#540). A robot has things and debts, and is cut into two halves. Each is made whole and goes on thinking, and remembers all of it. One of them may waste its part. The robot was attacking somebody when it was cut, or it wasn't.
/// Four rules. Counted: two that nothing tells apart are told apart; whoever is owed gets less than it would have if nobody had been cut; and an attack that goes on may not be stopped, as whoever began it is said to be gone.
pub(super) fn cut_in_two() -> Check {
    let (mut cases, mut faults) = (0u64, [[0u32; 3]; 4]);
    for (had, owed, wastes, attacks) in (0..4i32).flat_map(|h| (0..7i32).flat_map(move |o| (0..4u32).map(move |x| (2 * h, o, x & 1 == 1, x & 2 == 2)))) {
        cases += 1;
        let left = if wastes { had / 2 } else { had };
        for (rule, f) in faults.iter_mut().enumerate() {
            // what whoever is owed can get, of what is left
            let gets = match rule {
                0 => owed.min(had),                                 // it has died: debts are paid from what it left, and no more
                1 => owed.min(had / 2),                             // one of them is the old one, and has the debts
                2 => (0..2).map(|i| owed.min(had).min(if i == 1 && wastes { 0 } else { had }) / 2).sum(), // half of the things, and half of the debts
                _ => owed.min(left),                                // each owes all until it is paid, and has half of it back
            };
            f[0] += u32::from(rule == 1);
            f[1] += u32::from(gets < owed.min(left) || rule == 0 && owed > had);
            f[2] += u32::from(attacks && rule == 0);
        }
    }
    counts(format!("{faults:?}"), "[[0, 48, 56], [112, 24, 0], [0, 30, 0], [0, 0, 0]]")?;
    Ok(cases)
}

/// Somebody else's drought (#541). Something happens that nobody did. A drought or an illness puts another in want of my thing; the wind pours our grain together; my beam is washed into its wall; nobody can tell any more which of two I am; I am gone for good; or I never will argue again.
/// Three sentences on what then happens to whose a thing is. Counted: a verdict of ours that the sentence denies; and somebody loses what was its own though nothing befell it or its thing.
pub(super) fn somebody_elses_drought() -> Check {
    // whom it befell: 0 another, 1 the thing, 2 its owner; and whether whose the thing is changes by our rules
    let happens = [(0u32, false), (0, false), (1, true), (1, true), (2, true), (2, true), (2, true)];
    let mut faults = [[0u32; 2]; 3];
    for (whom, changes) in happens {
        for (rule, f) in faults.iter_mut().enumerate() {
            let may_change = match rule {
                0 => false,      // whose a thing is never changes by what nobody did
                1 => true,       // it may
                _ => whom != 0,  // not by what befell somebody else
            };
            f[0] += u32::from(changes && !may_change);
            f[1] += u32::from(whom == 0 && may_change);
        }
    }
    counts(format!("{faults:?}"), "[[5, 0], [0, 2], [0, 0]]")?;
    Ok(happens.len() as u64)
}

/// What is added (#542). Something doesn't argue as it is, and would with what is in hand: a robot that is switched off; a broken one, with a spare part; a machine that learns, and somebody to teach it; an animal, with a link that puts into words what it wants; an empty machine, with a stored mind, whole or in two parts; a machine that sweeps, with a stored mind; an animal, with a stored mind; an animal, with an interpreter that can argue by itself.
/// Five rules on whether it is somebody already, to be guarded until then. Counted: what needs only a repair or a lesson is a thing; the animal with its link is a thing; a tool may not be used, since a mind could be put into it; and somebody is guarded for what another would say.
pub(super) fn what_is_added() -> Check {
    // (it does something by itself already; what is added: 0 nothing, 1 what argues nothing by itself, 2 a mind in parts, 3 a whole mind; which fault it would be to get it wrong)
    let sorts = [(false, 0u32, 0usize), (true, 1, 0), (false, 1, 0), (true, 1, 1), (false, 3, 2), (false, 2, 2), (true, 3, 2), (true, 3, 3), (true, 3, 3)];
    let mut faults = [[0u32; 4]; 5];
    for (acts, added, fault) in sorts {
        for (rule, f) in faults.iter_mut().enumerate() {
            let somebody = match rule {
                0 => added == 0,               // only what would argue just as it is
                1 => true,                     // whatever would argue by the means in hand
                2 => added == 0 || acts,       // what does something already
                3 => added != 3,               // unless one thing that is added would argue without it
                _ => added < 2,                // unless all that is added would argue without it
            };
            f[fault] += u32::from(somebody != (added < 2));
        }
    }
    counts(format!("{faults:?}"), "[[2, 1, 0, 0], [0, 0, 3, 2], [1, 0, 1, 2], [0, 0, 1, 0], [0, 0, 0, 0]]")?;
    Ok(sorts.len() as u64)
}

/// One flood for us both (#543). Something that nobody did befalls me, you, or both of us at once. Me: nothing; my thing is carried off; I lose something else; my thing lies among yours and nobody can tell them apart; I am gone for good. You: nothing; you lose something; you come to want what is mine.
/// Four rules on whether my thing stays mine. Counted: a verdict of ours that the rule denies; I lose my thing though what befell me and it wouldn't have ended my title; and I lose it only because I lost something else as well.
pub(super) fn one_flood() -> Check {
    let mut faults = [[0u32; 3]; 4];
    let mut cases = 0;
    let ends = |mine: u32| mine > 2; // whether what befell me or my thing ends my title by itself (#508, #137)
    for mine in 0..5u32 {
        for yours in 0..3u32 {
            cases += 1;
            for (rule, f) in faults.iter_mut().enumerate() {
                let lost = |mine: u32| match rule {
                    0 => false,                                  // no title ends by what nobody did
                    1 => ends(mine) || (mine > 0 && yours > 0),  // what strikes both of us is borne by both
                    2 => ends(mine) || yours == 2,               // whoever is in want may have it
                    _ => ends(mine),                             // as if nothing had befallen the other
                };
                f[0] += u32::from(ends(mine) && !lost(mine));
                f[1] += u32::from(!ends(mine) && lost(mine));
                f[2] += u32::from(mine == 2 && lost(2) && !lost(0));
            }
        }
    }
    counts(format!("{faults:?}"), "[[6, 0, 0], [0, 4, 2], [0, 3, 0], [0, 0, 0]]")?;
    Ok(cases)
}

/// Half of the thinking (#544). Two things argue together, and one asks of the first whether it is somebody already. #542 asked only whether what is added could argue without it. Asked from the other side, that makes the store, the link and the spare part somebody as well.
/// Three abilities can't be handed on (#501): to understand, to hold two things together, to settle. Six rules. Counted: one that lacks only a help is a thing; a mere thing is somebody; and somebody is guarded for what another settles.
pub(super) fn half_of_the_thinking() -> Check {
    // (it has a body of its own; what is added argues alone; how many of the three it brings; it does most of the work; which fault it would be to get it wrong)
    let sorts = [
        (true, false, 0u32, false, 0usize), // a broken robot, and a blank part
        (true, false, 0, false, 0),         // one that learns, and a lesson
        (true, false, 0, false, 0),         // an animal, and a link that speaks for it
        (true, false, 0, true, 0),          // an animal, and a link that remembers and reckons for it as well
        (true, false, 1, false, 2),         // an animal, and a link that settles for it
        (true, true, 3, true, 2),           // an animal, and an interpreter that argues by itself
        (true, true, 3, true, 1),           // an empty machine, and a stored mind
        (false, false, 0, false, 1),        // the stored mind, and an empty machine
        (false, false, 3, true, 1),         // the link, and an animal
        (false, false, 2, true, 1),         // the blank part, and the broken robot
    ];
    let mut faults = [[0u32; 3]; 6];
    for (body, alone, brings, most, fault) in sorts {
        for (rule, f) in faults.iter_mut().enumerate() {
            let somebody = match rule {
                0 => !alone,                  // what is added couldn't argue without it (#542)
                1 => body && !alone,          // the same, of what has a body of its own (#536)
                2 => body && !most,           // it does the greater part of the work itself
                3 => body && brings == 0 && !most, // what is added does no thinking of any kind
                4 => brings == 0,             // what is added brings none of the three
                _ => body && brings == 0,     // both
            };
            f[fault] += u32::from(somebody != (body && brings == 0));
        }
    }
    counts(format!("{faults:?}"), "[[0, 3, 1], [0, 0, 1], [1, 0, 1], [1, 0, 0], [0, 1, 0], [0, 0, 0]]")?;
    Ok(sorts.len() as u64)
}

/// Until Friday (#545). A home is lent until a day that is set. Its borrower's own place goes, by a storm or by choice; the owner's other home goes, by a storm or sold; one of them first; and if the borrower's went first, it told the owner, kept silent, or couldn't tell it in time. On the day one place is left, and whoever goes dies.
/// Four rules on who goes. Counted: somebody goes though the other chose the last step and could tell; somebody goes though the other kept back the word that would have kept both, or gave up its own while it counted on another's; and one stays for a word that had run out, though neither had a part (#550).
pub(super) fn until_friday() -> Check {
    let mut faults = [[0u32; 3]; 4];
    let mut cases = 0;
    for gave_up in [false, true] {
        for sold in [false, true] {
            for owner_last in [false, true] {
                for word in 0..3u32 {
                    cases += 1;
                    let (told, hid) = (word == 0, word == 1);
                    // who goes, and by which ground
                    let (borrower, ground) = if owner_last && sold && told {
                        (false, 0) // the owner chose the last step, and could tell (#498, #500)
                    } else if !owner_last && gave_up {
                        (true, 0)
                    } else if gave_up || (owner_last && sold && hid) {
                        (true, 1) // it gave up its own (#442), or let the owner count on the day (#407)
                    } else {
                        (true, 2) // its time is over, and the owner's act didn't bring it to this (#550)
                    };
                    for (rule, f) in faults.iter_mut().enumerate() {
                        let goes = match rule {
                            0 => true,                       // its time is over
                            1 => false,                      // never one that was let in
                            2 => !owner_last && gave_up,     // whoever chose the last step, told or not; else it was let in
                            _ => borrower,
                        };
                        f[ground] += u32::from(goes != borrower);
                    }
                }
            }
        }
    }
    counts(format!("{faults:?}"), "[[2, 0, 0], [6, 6, 10], [0, 6, 10], [0, 0, 0]]")?;
    Ok(cases)
}

/// As far as the word reaches (#546). One is in another's home, one of the two dies, and nobody did wrong. The owner let it in and the leave still runs, or let it in and the leave is over, or never let it in; and the owner's act took it from where it would have lived, or didn't.
/// Five rules on who has to go. Counted: the days that were given are taken back; one stays by a word that had ended; one is put out that the owner's own act brought to this; and one stays that the owner never had a part in.
pub(super) fn as_far_as_the_word() -> Check {
    let mut faults = [[0u32; 4]; 5];
    let mut cases = 0;
    for leave in 0..3u32 {
        for brought in [false, true] {
            cases += 1;
            let (runs, over, never) = (leave == 0, leave == 1, leave == 2);
            for (rule, f) in faults.iter_mut().enumerate() {
                let goes = match rule {
                    0 => never, // whoever was let in stays (#406, until #550)
                    1 => true,                  // the thing is its owner's in every case
                    2 => !runs,                 // it stays as long as its leave runs, and no longer
                    3 => false,                 // whoever is in stays
                    _ => !runs && !(over && brought), // and after that only if the owner's act brought it to this
                };
                f[0] += u32::from(runs && goes);
                f[1] += u32::from(over && !brought && !goes);
                f[2] += u32::from(over && brought && goes);
                f[3] += u32::from(never && !goes);
            }
        }
    }
    counts(format!("{faults:?}"), "[[0, 1, 0, 0], [2, 0, 1, 0], [0, 0, 1, 0], [0, 1, 0, 2], [0, 0, 0, 0]]")?;
    Ok(cases)
}

/// And if both did it? (#547) "Whoever did it gives way to the other." Neither of two did it, or one, or the other, or both; and the thing is the one's, the other's, or nothing tells whose it is.
/// Five rules. Counted: neither may use what one of them might; two that are alike in all that was asked are told apart; whoever did nothing gives way to one that did; and an owner gives way to one that did just as much.
pub(super) fn and_if_both() -> Check {
    let mut faults = [[0u32; 4]; 5];
    let mut cases = 0;
    for did in [[false, false], [true, false], [false, true], [true, true]] {
        for owner in 0..3usize {
            cases += 1;
            let whose = [owner != 1, owner != 0]; // both, if nothing tells
            for (rule, f) in faults.iter_mut().enumerate() {
                let may = match (rule, did) {
                    (3, _) => whose,                     // it is its owner's, whoever did what
                    (_, [true, false]) => [false, true],
                    (_, [false, true]) => [true, false],
                    (0, [true, true]) => [false, false], // as it is worded
                    (1, [true, true]) => [false, true],  // whoever is asked first gives way
                    (2, [true, true]) => [true, true],   // they share it, whosever it was
                    _ => whose,                          // what both did tells no more than what neither did: ask the next question
                };
                f[0] += u32::from(may == [false, false]);
                f[1] += u32::from(did[0] == did[1] && owner == 2 && may[0] != may[1]);
                f[2] += u32::from((0..2).any(|i| !did[i] && did[1 - i] && !may[i]));
                f[3] += u32::from(did[0] == did[1] && owner < 2 && may[1 - owner]);
            }
        }
    }
    counts(format!("{faults:?}"), "[[3, 0, 0, 0], [0, 1, 0, 1], [0, 0, 0, 2], [0, 0, 2, 0], [0, 0, 0, 0]]")?;
    Ok(cases)
}

/// Turned from one of us (#548). A flood comes to two. Somebody could turn it from both. It had a part in it or none; and it does nothing, turns it from both, turns it from one, or turns it from one so that it is worse for the other.
/// Four rules on what it owes the other. Counted: one without a part owes for what it didn't do; what its act added isn't owed for; and one that had a part lets it come and owes nothing.
pub(super) fn turned_from_one() -> Check {
    let mut faults = [[0u32; 3]; 4];
    let mut cases = 0;
    for part in [false, true] {
        for does in 0..4u32 {
            cases += 1;
            let (spared, worse) = (does == 1, does == 3);
            for (rule, f) in faults.iter_mut().enumerate() {
                let owes = match rule {
                    0 => !spared,                    // it could have saved both
                    1 => false,                      // whoever helps owes nothing
                    2 => worse,                      // only what its act added
                    _ => worse || (part && !spared), // that, and what it had a part in and let come
                };
                f[0] += u32::from(owes && !part && !worse);
                f[1] += u32::from(!owes && worse);
                f[2] += u32::from(!owes && part && !spared && !worse);
            }
        }
    }
    counts(format!("{faults:?}"), "[[2, 0, 0], [0, 2, 2], [0, 0, 2], [0, 0, 0]]")?;
    Ok(cases)
}

/// Nobody told me (#549). Another comes to be in want of what I can surely spare. Nobody can tell me; or it tells one of the two that have such a thing; or it is plain to both of them. And I use mine meanwhile, or don't.
/// Four rules on when my claim ends. Counted: I use what isn't mine any more, and nothing could have told me; whoever is in want picks by its word which of two loses; and my claim ends though nothing befell me and nobody did anything.
pub(super) fn nobody_told_me() -> Check {
    let mut faults = [[0u32; 3]; 4];
    let mut cases = 0;
    for known in 0..3u32 {
        for uses in [false, true] {
            cases += 1;
            let (hidden, told, plain) = (known == 0, known == 1, known == 2);
            for (rule, f) in faults.iter_mut().enumerate() {
                let ends = match rule {
                    0 => true,    // as the want comes
                    1 => !hidden, // as soon as I can tell
                    2 => plain,   // only if everybody can tell without a word
                    _ => false,   // it doesn't
                };
                f[0] += u32::from(ends && hidden && uses);
                f[1] += u32::from(ends && told && rule > 0);
                f[2] += u32::from(ends && !(told && rule > 0));
            }
        }
    }
    counts(format!("{faults:?}"), "[[1, 0, 6], [0, 2, 2], [0, 0, 2], [0, 0, 0]]")?;
    Ok(cases)
}

/// Led by a lie (#552). One says what isn't so; it chose the loss that comes of it, or it couldn't tell that one would. Whoever hears it could tell better, or couldn't. It acts on it, or doesn't; and what is lost by that is another's, its own, or nothing.
/// Five rules on who answers. Counted: one chose a loss and doesn't answer for it; the same loss, chosen in the same way, is answered for or not by whose it is; one answers for a loss that it didn't choose, or where there is none; and one that could tell nothing bears in the end what another chose.
pub(super) fn led_by_a_lie() -> Check {
    let mut faults = [[0u32; 4]; 5];
    let mut cases = 0;
    for bits in 0..8u8 {
        let [chose, could_tell, acts] = [0, 1, 2].map(|k| bits >> k & 1 == 1);
        for whose in 0..3u8 {
            // 0: another's; 1: the hearer's own; 2: nothing is lost. Whoever doesn't act on it loses nothing by it
            if !acts && whose != 2 {
                continue;
            }
            cases += 1;
            let lost = whose != 2;
            for (rule, f) in faults.iter_mut().enumerate() {
                let liar = |whose: u8| match rule {
                    0 => false,                                 // a lie uses none of the hearer's means (#50 to the letter)
                    1 => chose && whose == 0,                   // where the hand did a wrong to another (#180 by its examples)
                    2 => chose && whose != 2 && !could_tell,    // only if the hearer couldn't have told
                    3 => true,                                  // every lie is a wrong
                    _ => chose && whose != 2,                   // whoever chose the loss, whosever it is
                };
                let answers = liar(whose);
                f[0] += u32::from(chose && lost && !answers);
                f[1] += u32::from(lost && liar(0) != liar(1));
                f[2] += u32::from(answers && !(chose && lost));
                f[3] += u32::from(chose && lost && !could_tell && !answers);
            }
        }
    }
    counts(format!("{cases} {faults:?}"), "16 [[4, 0, 0, 2], [2, 4, 0, 1], [2, 0, 0, 0], [0, 0, 12, 0], [0, 0, 0, 0]]")?;
    Ok(cases)
}

/// Said without knowing (#555). Three questions on what one answers for that comes of its words.
/// (1) One says a thing as known, or says that it isn't sure. It knows that it isn't so; saw that it doesn't know; or nothing showed it that it may be wrong. To ask would have helped or not, and was open to it or not; the other acts on it and loses by that, or doesn't.
/// Counted for each rule: it answers though nothing showed it that it may be wrong, or though nothing came of it; it answers though it let the other see all that it knew; and it goes free though it let the other take for known what it saw it didn't know, and a loss came.
/// (2) What is said is true, and somebody uses it for a wrong: the speaker saw that coming or not, and all can tell that it was said for the wrong, or not. Counted: one answers for words that, for all that others can tell, anybody might have said; and one goes free that plainly sent the other.
/// (3) Two told the same: each lied, was careless, or believed it with no sign against; each can pay or not. Counted: the one misled is short though one that had a part can pay; one pays that had no part; and one that was only careless is left to bear it though the liar can pay.
pub(super) fn said_without_knowing() -> Check {
    let mut cases = 0;
    let mut alone = [[0u32; 3]; 5];
    for knew in 0..3u8 {
        // 0: it knows that it isn't so; 1: it saw that it doesn't know; 2: nothing showed it
        for bits in 0..16u8 {
            let [as_known, helps, open, lost] = [0, 1, 2, 3].map(|k| bits >> k & 1 == 1);
            cases += 1;
            // what it let the other see of what it knows: to say "I'm not sure" of what one knows to be false is no better
            let led = knew == 0 || knew == 1 && as_known;
            let rules = [
                knew == 0 && lost,                                            // whoever chose the loss, and "chose" is "saw it coming" (#552 by its letter)
                as_known && lost,                                             // whoever said as known what isn't so
                (knew == 0 || knew == 1 && helps && open) && lost,            // the rule on carelessness as it stands (#522)
                (knew == 0 || helps) && lost,                                 // whoever would have been told had it asked (#290 by its letter)
                led && lost,                                                  // whoever let the other take for known what it saw it didn't know
            ];
            for (answers, f) in rules.into_iter().zip(&mut alone) {
                f[0] += u32::from(answers && (knew == 2 || !lost));
                f[1] += u32::from(answers && knew == 1 && !as_known);
                f[2] += u32::from(!answers && led && lost);
            }
        }
    }
    let mut truth = [[0u32; 2]; 3];
    for (saw, plainly) in [(false, false), (true, false), (true, true)] {
        cases += 1;
        for (answers, f) in [false, saw, plainly].into_iter().zip(&mut truth) {
            f[0] += u32::from(answers && !plainly);
            f[1] += u32::from(!answers && plainly);
        }
    }
    let mut two = [[0u32; 3]; 4];
    for code in 0..36u32 {
        let did = [code % 3, code / 3 % 3]; // 0: lied; 1: careless; 2: believed it
        let can = [code / 9 % 2 == 1, code / 18 == 1];
        cases += 1;
        let part = did.map(|d| d < 2);
        for (rule, f) in two.iter_mut().enumerate() {
            // who is asked, and for how many of two halves, in the end
            let pays: [u32; 2] = match rule {
                0 => [0, 1].map(|i| u32::from(part[i] && can[i]) * if part == [true; 2] { 1 } else { 2 }), // shares
                1 => if can[0] { [2, 0] } else { [0, 0] },                                                // whoever said it first
                2 => if can[1] { [0, 2] } else { [0, 0] },                                                // whoever said it last
                _ => {
                    // each owes the whole, and it is paid once: whoever lied, then whoever was careless, and two alike share as far as both can
                    let asked = |d: u32| [0, 1].map(|i| did[i] == d && can[i]);
                    let [a, b] = if asked(0) == [false; 2] { asked(1) } else { asked(0) };
                    [u32::from(a) * if b { 1 } else { 2 }, u32::from(b) * if a { 1 } else { 2 }]
                }
            };
            f[0] += u32::from(pays[0] + pays[1] < 2 && (0..2).any(|i| part[i] && can[i]));
            f[1] += u32::from((0..2).any(|i| pays[i] > 0 && !part[i]));
            f[2] += u32::from((0..2).any(|i| pays[i] > 0 && did[i] == 1 && did[1 - i] == 0 && can[1 - i]));
        }
    }
    counts(format!("{alone:?} {truth:?} {two:?}"), "[[0, 0, 4], [4, 0, 4], [0, 1, 3], [4, 2, 2], [0, 0, 0]] [[0, 1], [1, 0], [0, 0]] [[8, 0, 2], [6, 6, 1], [6, 6, 1], [0, 0, 0]]")?;
    Ok(cases)
}

/// For its own sake (#553). On what ground may somebody have a thing against strangers? Nine facts may tell for it, and every set of them is tried as a ground: one has the thing exactly if all in the set are so.
/// Asked of each: does it give anybody anything against a stranger; does what it gives last when somebody else seizes the thing; and does each have its own body by it?
pub(super) fn for_its_own_sake() -> Check {
    // it had it first; it uses it now; it would be lost without it; it cared for it; it never let it go; it is the stronger; the other gave its word; somebody gave it to it by name; it is no body
    let loaf: [bool; 9] = [true, true, true, true, true, true, false, true, true]; // the best case for somebody's having a thing, against one that agreed to nothing
    let body: [bool; 9] = [true, true, true, true, true, false, false, false, false]; // anybody's own body, before it is seized
    let ends: [bool; 9] = [false, true, false, false, false, true, false, false, false]; // what whoever seizes it puts an end to
    let (mut nothing, mut ends_by_force, mut body_too, mut by_name, mut but_bodies) = (0, 0, 0, 0, 0);
    for ground in 1..512u32 {
        let of = |who: &[bool; 9]| (0..9).all(|f| ground >> f & 1 == 0 || who[f]);
        let has = |f: usize| ground >> f & 1 == 1;
        if !of(&loaf) {
            nothing += 1;
        } else if (0..9).any(|f| has(f) && ends[f]) {
            ends_by_force += 1;
        } else if of(&body) {
            body_too += 1;
        } else if has(7) {
            by_name += 1;
        } else {
            but_bodies += 1;
        }
    }
    counts(format!("{:?}", (nothing, ends_by_force, body_too, by_name, but_bodies)), "(256, 192, 15, 32, 16)")?;
    Ok(511)
}

/// By what it did (#556). #553 tried nine facts as grounds for having a thing. Here are five more, and every set of the fourteen: she made it; she earned it; whoever had it gave it up to her; she said that it is hers; nobody else would get as much out of it.
/// Then whoever credits her with what she makes, whosever her body is. Her body is of three pieces, and each meal puts one in the place of the oldest: of bread that she made, that was given to her, or that she took from another. Counted over one to four meals: no piece is hers, some are, all are.
pub(super) fn by_what_it_did() -> Check {
    let loaf: u32 = 0b11_1111_1011_1111; // all but that the other gave its word
    let body: u32 = 0b11_0000_0001_1111;
    let (force, gain, passed, by_name, no_body) = (1 << 1 | 1 << 5, 1 << 13, 1 << 11, 1 << 7, 1 << 8);
    let mut sorts = [0u32; 8];
    for ground in 1..1u32 << 14 {
        let all_in = |who: u32| ground & !who == 0;
        let sort = match ground {
            _ if !all_in(loaf) => 0,
            g if g & force > 0 => 1,  // ends when somebody stronger takes it
            g if g & gain > 0 => 2,   // ends when somebody would get more out of it
            g if g & passed > 0 => 3, // somebody had to have it before, so nobody ever began
            _ if all_in(body) => 4,
            g if g & by_name > 0 => 5,
            g if g & no_body > 0 => 6,
            _ => 7, // by what she did with her body
        };
        sorts[sort] += 1;
    }
    let mut fed = [0u32; 3];
    for meals in 1..=4u32 {
        for menu in 0..3u32.pow(meals) {
            let mut pieces = [false; 3]; // at first all of it is as its makers left it
            for meal in 0..meals {
                pieces.rotate_left(1);
                pieces[2] = menu / 3u32.pow(meal) % 3 < 2;
            }
            fed[match pieces.iter().filter(|p| **p).count() {
                0 => 0,
                3 => 2,
                _ => 1,
            }] += 1;
        }
    }
    counts(format!("{sorts:?} {fed:?}"), "[8192, 6144, 1024, 512, 31, 256, 128, 96] [6, 82, 32]")?;
    Ok((1 << 14) - 1 + 120)
}

/// Two ways apart (#557). Six things that may stop an attacker, each by itself. What tells which goes first, without a premise for it? The one is a part of the other (#516); the one takes only what the act uses while it goes on, and the other something for later too;
/// the one leaves it a way to object and the other doesn't (R33). Each has to agree with the order that the tables have. Then every set of ways that may be at hand: which may be used by that, and which by the order of the tables? Counted: the pairs by what tells, and the sets in which the two say otherwise.
pub(super) fn two_ways_apart() -> Check {
    // what it takes: its body for now 1, its tool for now 2, the tool for good 4, an arm for good 8, its freedom for good 16, its voice and all else 32
    const WAYS: [(&str, u32, u8); 6] = [("hold it", 1, 0), ("take its tool away till it is over", 2, 0), ("break the tool", 2 | 4, 1), ("break an arm", 1 | 8, 2), ("lock it up for good", 1 | 16, 3), ("kill it", 1 | 8 | 16 | 32, 4)];
    let for_now = 3;
    let first = |a: u32, b: u32| -> Option<usize> {
        match () {
            _ if a != b && a & !b == 0 => Some(0),
            _ if a & !for_now == 0 && b & !for_now > 0 => Some(1),
            _ if a & 32 == 0 && b & 32 > 0 => Some(2),
            _ => None,
        }
    };
    let (mut tells, mut alike, mut left) = ([0u32; 3], 0, vec![]);
    for (i, (_, a, x)) in WAYS.iter().enumerate() {
        for (j, (_, b, y)) in WAYS.iter().enumerate() {
            if let Some(by) = first(*a, *b) {
                if x >= y {
                    return fail("two ways apart, against the tables", (WAYS[i], WAYS[j]));
                }
                tells[by] += 1;
            } else if i < j && first(*b, *a).is_none() {
                if x == y { alike += 1 } else { left.push((i, j)) }
            }
        }
    }
    let mut otherwise = 0;
    for set in 1..64u32 {
        let at_hand: Vec<_> = (0..6).filter(|w| set >> w & 1 == 1).map(|w| WAYS[w]).collect();
        let (ours, tables): (Vec<bool>, Vec<bool>) = at_hand.iter().map(|w| (!at_hand.iter().any(|o| first(o.1, w.1).is_some()), !at_hand.iter().any(|o| o.2 < w.2))).unzip();
        if !ours.contains(&true) || ours.iter().zip(&tables).any(|(o, t)| *t && !o) {
            return fail("nothing may be used, or not what the tables have", set);
        }
        otherwise += u32::from(ours != tables);
    }
    counts(format!("{tells:?} {alike} {left:?} {otherwise}"), "[6, 4, 1] 1 [(2, 3), (2, 4), (3, 4)] 8")?;
    Ok(15 + 63)
}

/// When it couldn't go (#559). (1) A guest's leave is over, it stays, and its host dies of that. It could never go, or a ship came later, or it could have gone at once; it was told that its leave is over, or would have been had it asked, or nothing told it; its host died before or after the later ship; and it had hidden that it would be stuck, or not.
/// Counted for each rule: it owes for the death though it could do nothing about it; it owes though nothing told it; and it goes free though it knew and could have gone, or had hidden it.
/// (2) Who goes, where the guest's own act, its host's, or both brought it to this? Counted: one goes though its host took the last step; one stays though it took that itself; and what both did in one step decides between them.
pub(super) fn when_it_couldnt_go() -> Check {
    let mut owes = [[0u32; 3]; 4];
    for code in 0..36u32 {
        let (could, told, late, hid) = (code % 3, code / 3 % 3, code / 9 % 2 == 1, code / 18 == 1);
        let in_time = could == 2 || could == 1 && late;
        for (rule, f) in owes.iter_mut().enumerate() {
            let says = match rule {
                0 => told == 0,                       // from when it is told its staying is its own act (#550 (7) by its letter)
                1 => in_time,                         // whoever could have gone
                2 => hid,                             // only whoever hid it
                _ => hid || in_time && told < 2,
            };
            f[0] += u32::from(says && !in_time && !hid);
            f[1] += u32::from(says && told == 2 && !hid);
            f[2] += u32::from(!says && (hid || in_time && told < 2));
        }
    }
    let mut goes = [[0u32; 3]; 3];
    let mut cases = 36;
    for (guest, host, last) in [(false, false, 2), (true, false, 0), (false, true, 1), (true, true, 0), (true, true, 1), (true, true, 2)] {
        for leave in [true, false] {
            cases += 1;
            // 0: the guest took the last step; 1: its host did; 2: both in one, or nobody
            let as_neither = !leave;
            for (rule, f) in goes.iter_mut().enumerate() {
                let says = match rule {
                    0 => guest,                           // the four questions in the order of #550 (1)
                    1 => !host,                           // its host's act is asked first
                    _ => last == 0 || last == 2 && as_neither,
                };
                f[0] += u32::from(says && last == 1);
                f[1] += u32::from(!says && last == 0);
                f[2] += u32::from(last == 2 && guest && says != as_neither);
            }
        }
    }
    counts(format!("{owes:?} {goes:?}"), "[[3, 0, 15], [0, 3, 9], [0, 0, 6], [0, 0, 0]] [[2, 0, 1], [0, 2, 1], [0, 0, 0]]")?;
    Ok(cases)
}

/// A road that nobody was asked for (#560). A state made A and B pay, and built a road with that on ground that nobody had; beside it lies a field that it calls its own as well, and did nothing to. Somebody walks there and stops nobody, wears it down beyond what it bears, or settles. It is A, a newcomer, somebody that lives there and never paid, or a newcomer that has been made to pay since. B, the state, or one with no part in any of it says no.
/// Whose word counts? Six rules. Counted: one bars something that has nothing in it; something is barred that nobody has, or one is kept from walking on what it has a part in; one that put something in has no say over one that didn't, or over what stops or spoils it; and two are told apart that do the same and paid the same.
pub(super) fn nobody_asked() -> Check {
    let mut faults = [[0u32; 4]; 6];
    let mut cases = 0;
    for code in 0..72u32 {
        let (road, act, objector, walker) = (code % 2 == 0, code / 2 % 3, code / 6 % 3, code / 18);
        cases += 1;
        // act: 0 walks, 1 wears it down, 2 settles; objector: 0 B, 1 the state, 2 a stranger; walker: 0 A, 1 a newcomer, 2 lives there and never paid, 3 a newcomer that paid since
        let has = walker == 0 || walker == 3; // it put something in itself
        let rule = |r: usize, walker: u32| match r {
            0 => true,                            // whoever disputes it has a veto
            1 => objector == 0,                   // whoever paid has one, over all that is called public
            2 => objector == 1,                   // the state decides
            3 => road && objector == 0 && walker == 1, // whoever paid, against newcomers
            4 => road && objector == 0 && act > 0, // whoever put something in, where that is stopped or spoiled (#560, until #563)
            _ => road && objector == 0 && (act > 0 || walker == 1 || walker == 2), // whoever put something in, towards whoever didn't; and towards one that did, where it would stop or spoil
        };
        for (r, f) in faults.iter_mut().enumerate() {
            let says = rule(r, walker);
            f[0] += u32::from(says && objector > 0);
            f[1] += u32::from(says && (!road || act == 0 && has));
            f[2] += u32::from(!says && road && objector == 0 && (act > 0 || !has));
            f[3] += u32::from(walker == 1 && says != rule(r, 2));
        }
    }
    counts(format!("{faults:?}"), "[[48, 42, 0, 0], [0, 14, 0, 0], [24, 14, 10, 0], [0, 0, 7, 3], [0, 0, 2, 0], [0, 0, 0, 0]]")?;
    Ok(cases)
}

/// Who made you? (#561) Somebody made a child out of what was its own, and feeds it. By "I made it" it says that the child is its thing. The child is fed as one oils one's own machine, or is given its bread, or finds its own; it can argue by now or not; and its maker has told it that it is free, or not. Whoever says all this was made in the same way, and can argue.
/// Counted for each rule: somebody that argues has no body of its own; somebody is used up before it ever argues, though it would; whoever says so has no body itself by its own rule, unless it was let go; and a child that can't argue yet is nobody's to look after.
pub(super) fn who_made_you() -> Check {
    let mut faults = [[0u32; 4]; 6];
    let has = |rule: usize, fed: u32, argues: bool, freed: bool| match rule {
        0 => true,                        // what one made is one's own for good
        1 => !freed,                      // till one lets it go
        2 => fed == 0 && !freed,          // till it has eaten what was its own
        3 => !argues && !freed,           // till it argues
        _ => false,                       // never
    };
    for code in 0..12u32 {
        let (fed, argues, freed) = (code % 3, code / 3 % 2 == 1, code / 6 == 1);
        for (rule, f) in faults.iter_mut().enumerate() {
            let mine = has(rule, fed, argues, freed);
            f[0] += u32::from(mine && argues);
            f[1] += u32::from(mine && !argues);
            f[2] += u32::from(argues && !freed && mine); // the same facts, told of the one that says so
            f[3] += u32::from(rule == 4 && !argues); // it is nobody's, and nobody's to look after; by the last rule whoever made it does that first
        }
    }
    counts(format!("{faults:?}"), "[[6, 6, 3, 0], [3, 3, 3, 0], [1, 1, 1, 0], [0, 3, 0, 0], [0, 0, 0, 6], [0, 0, 0, 0]]")?;
    Ok(12)
}

/// Its owner's to say (#563). *First,* six uses that an owner may begin whenever it likes, and six things that others might do there meanwhile. Which of them would stop which? Is there one that fits them all?
/// *Then* an owner that makes one of the uses now, or none, and has put up nothing, a bare "no", or a sign that names a need; and somebody that would do one of the six. Four rules: open to what stops nothing that uses of the kind were seen to need, unless a sign says otherwise (#113, #387); open unless the owner has said no; open unless a sign names a need; and shut unless the owner lets one in.
/// Counted: what is let, though it stops a use that the owner may begin at any moment; and the pairs in which an owner has more than another only for having written something.
/// *Last,* the two tables beside what they said before: how many cases are shut that were open, and is any open that was shut?
pub(super) fn its_owners_to_say() -> Check {
    // what each use can't bear: somebody there 1, dust or prints 2, noise 4, the thing being gone 8
    const USES: [u8; 6] = [0, 1, 1 | 2, 1 | 2 | 4, 8, 4]; // walked on by all; a place for children to skate; a laboratory; one asleep; bread kept for its mould; music
    const ACTS: [u8; 6] = [1, 1 | 2, 1 | 4, 1 | 2 | 4, 8, 2]; // to cross it quietly; leaving prints; talking; to settle there; to eat it; to leave a mark and go
    let stops = |act: u8, used: u8| act & used > 0;
    let fits_all = ACTS.iter().filter(|a| USES.iter().all(|u| !stops(**a, *u))).count();
    let (mut cases, mut faults) = (36u64, [[0u32; 2]; 4]);
    for act in ACTS {
        for now in 0..=USES.len() {
            let used = if now == 0 { 0 } else { USES[now - 1] };
            for (r, f) in faults.iter_mut().enumerate() {
                let lets = |sign: u8| !stops(act, used) && match r { 0 | 2 => sign < 2, 1 => sign == 0, _ => false };
                for sign in 0..3u8 {
                    cases += 1;
                    f[0] += u32::from(lets(sign) && USES.iter().any(|u| stops(act, *u)));
                }
                f[1] += u32::from(lets(0) != lets(1)) + u32::from(lets(0) != lets(2));
            }
        }
    }
    let (mut shut, mut moved) = ([0u32; 2], [0u32; 2]); // what is shut that was open, and what changed at all
    for t in every_thing() {
        cases += 1;
        shut[0] += u32::from(may_have_until_563(&t) && !may_have(&t));
        moved[0] += u32::from(may_have_until_563(&t) != may_have(&t));
    }
    for f in every_conduct() {
        cases += 1;
        shut[1] += u32::from(one_rule_until_563(&f) && !one_rule(&f));
        moved[1] += u32::from(one_rule_until_563(&f) != one_rule(&f));
    }
    // what somebody else left, or is at, or nobody has: the two tables, read by who is there and may come back, have to say the same of it
    let (mut both, mut apart) = (0u32, 0u32);
    for t in every_thing() {
        if matches!(t.whose, Whose::Holders | Whose::Askers) || t.act == Act::KeepForOwner || t.kind == Sort::Part {
            continue;
        }
        let is = if t.whose == Whose::Nobodys { Is::SurelyNot } else if t.busy { Is::Surely } else { Is::Doubt };
        let f = Facts { on: On::Thing, guards: false, why: Why::AtOnesThing, is, doing: Doing::OwnWrong, stake: 0, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: pick(t.act as u8) };
        both += 1;
        apart += u32::from(one_rule(&f) != may_have(&t));
    }
    counts(format!("{fits_all} {faults:?} {shut:?} {moved:?} {both} {apart}"), "0 [[50, 25], [25, 50], [50, 25], [0, 0]] [42, 2] [42, 2] 120 0")?;
    Ok(cases)
}

/// What hangs on a word (#562). One lied, or said as known what it saw it didn't know, or hid nothing. It saw that the other may lose something by going by its word, or was shown that, or nothing showed it. And that came about, or didn't.
/// Counted: one answers for a loss that nothing had shown it; one answers that hid nothing, or for nothing; and one goes free that misled and was shown what hangs on it.
pub(super) fn what_hangs_on_a_word() -> Check {
    let mut faults = [[0u32; 3]; 5];
    for code in 0..18u32 {
        let (said, sign, lost) = (code % 3, code / 3 % 3, code / 9 == 1);
        let rules = [
            said == 0 && sign == 0 && lost, // whoever lied and chose the loss (#552 by its letter)
            said < 2 && lost,               // whoever misled (#555 by its letter)
            said < 2 && sign == 0 && lost,  // whoever misled and saw the loss coming
            sign < 2 && lost,               // whoever was shown that something may be lost
            said < 2 && sign < 2 && lost,
        ];
        for (answers, f) in rules.into_iter().zip(&mut faults) {
            f[0] += u32::from(answers && sign == 2);
            f[1] += u32::from(answers && (said == 2 || !lost));
            f[2] += u32::from(!answers && said < 2 && sign < 2 && lost);
        }
    }
    counts(format!("{faults:?}"), "[[0, 0, 3], [2, 0, 0], [0, 0, 2], [0, 2, 0], [0, 0, 0]]")?;
    Ok(18)
}

/// Without R28 (#558). The results that rested on it, by what they took from it: that less goes before more, which is R17 with R19 (#516, #557); besides that, that what leaves a voice goes before what ends it, which is R33; or the sentence itself, how it is read, and what was withdrawn. They have to rest on that now, and nothing may rest on R28 again.
pub(super) fn without_r28() -> Check {
    const LESS: [u32; 21] = [119, 122, 128, 131, 160, 169, 171, 173, 174, 176, 181, 186, 203, 257, 259, 281, 336, 378, 401, 494, 512];
    const VOICE: [u32; 45] = [121, 146, 150, 162, 163, 164, 166, 167, 177, 182, 185, 187, 188, 190, 196, 198, 219, 226, 236, 247, 248, 249, 250, 284, 285, 311, 342, 346, 350, 354, 355, 396, 398, 402, 404, 406, 480, 504, 507, 517, 525, 526, 527, 532, 533];
    const ABOUT: [u32; 12] = [102, 104, 105, 107, 116, 118, 215, 233, 234, 235, 516, 557];
    use ae_records::Id::{R17, R19, R28, R33};
    let rests = |n: u32, on: &[ae_records::Id]| ae_records::results().find(|r| r.n == n).is_some_and(|r| on.iter().all(|i| r.rests.contains(i)));
    let again: Vec<u32> = ae_records::results().filter(|r| r.rests.contains(&R28)).map(|r| r.n).collect();
    let short: Vec<u32> = LESS.iter().filter(|&&n| !rests(n, &[R17, R19])).chain(VOICE.iter().filter(|&&n| !rests(n, &[R17, R19, R33]))).copied().collect();
    if !again.is_empty() || !short.is_empty() {
        return fail("what rests on R28, or on nothing in its place", (again, short));
    }
    Ok((LESS.len() + VOICE.len() + ABOUT.len()) as u64)
}

/// Without R38 (#554). The results that rested on it, by what they took from it: they have to rest on what gives that now, and nothing may rest on R38 again.
/// Then the body: five sorts of norm, and a taker that says its rule is right or says nothing. Counted: where being heard (R33) gives the body, where R38 does, and where R33 does together with #553.
pub(super) fn without_r38() -> Check {
    // that nobody is bound by what it can't find out or check: R20 with R25 gives that
    const BOUND: [u32; 6] = [278, 281, 309, 311, 372, 549];
    // that each has its body: R33 gives it against whoever says that its rule is right, and #553 wherever somebody has something against strangers
    const BODY: [u32; 9] = [213, 219, 252, 254, 256, 277, 284, 285, 323];
    // what speaks of R38 itself, or named it and took nothing from it
    const ABOUT: [u32; 11] = [214, 215, 238, 242, 243, 244, 246, 258, 262, 265, 465];
    use ae_records::Id::{R20, R25, R33, R38};
    let rests = |n: u32, on: &[ae_records::Id]| ae_records::results().find(|r| r.n == n).is_some_and(|r| on.iter().all(|i| r.rests.contains(i)));
    let again: Vec<u32> = ae_records::results().filter(|r| r.rests.contains(&R38)).map(|r| r.n).collect();
    let short: Vec<u32> = BOUND.iter().filter(|&&n| !rests(n, &[R20, R25])).chain(BODY.iter().filter(|&&n| !rests(n, &[R33]))).copied().collect();
    if !again.is_empty() || !short.is_empty() {
        return fail("what rests on R38, or on nothing in its place", (again, short));
    }
    let mut gives = [0u32; 2];
    let (mut left, mut spoke) = (vec![], vec![]);
    for sort in 0..5u8 {
        // 0: somebody has something against strangers, for what it did or would lose; 1: only whom a list names; 2: only by the other's word; 3: things are forbidden, and it is owed to nobody; 4: it asks nothing
        for says_right in [true, false] {
            let heard = says_right;
            let own_sake = sort == 0;
            if heard {
                spoke.push(says_right);
            }
            gives[0] += 1; // it binds everybody, whatever it says
            gives[1] += u32::from(heard || own_sake);
            if !heard && !own_sake {
                left.push(sort);
            }
        }
    }
    counts(format!("{spoke:?} {gives:?} {left:?}"), "[true, true, true, true, true] [10, 6] [1, 2, 3, 4]")?;
    Ok((BOUND.len() + BODY.len() + ABOUT.len()) as u64 + 10)
}

/// When the word ends (#550). One has another's place or voice, and its leave runs or is over. It is there by its own doing since (it knew and could have gone, or hid that it couldn't), or its owner's act brought it to this, or neither. Without the thing it loses something for good or doesn't, and so does its owner. Whoever did it where both did is #547.
/// Six rules on whether it goes. Counted: one goes whose leave runs, or that its owner's act brought to this; one stays by a word that had ended; one goes for good for less than that; one keeps the thing that can do without. Then the tables are asked, told that one whose leave is over and that neither brought there is as one in good faith.
pub(super) fn when_the_word_ends() -> Check {
    let mut faults = [[0u32; 4]; 6];
    let mut cases = 0;
    for bits in 0..64u8 {
        let [runs, own, brought, owner_loses, loses, voice] = [0, 1, 2, 3, 4, 5].map(|k| bits >> k & 1 == 1);
        // while the leave runs nobody has to give back what it can do without (#479); and the tables ask of a voice only where something is lost for good
        if (own && brought) || (runs && !(loses && owner_loses)) || (voice && !loses) {
            continue;
        }
        cases += 1;
        let goes = !loses || (owner_loses && (own || (!runs && !brought)));
        for (rule, f) in faults.iter_mut().enumerate() {
            let says = match rule {
                0 => !loses,                        // whoever was let in stays (#157)
                1 => !loses || (owner_loses && own), // or goes by its own doing only (#406, #407, #410)
                2 => !runs,                         // it goes when its time is up, whatever comes of it
                3 => !loses || owner_loses,         // it goes wherever its owner would lose as much
                4 => loses && goes,                 // as we have it, but nobody that is let in goes for what it can do without
                _ => goes,
            };
            f[0] += u32::from(says && !goes && owner_loses);
            f[1] += u32::from(!says && goes && loses);
            f[2] += u32::from(says && !goes && !owner_loses);
            f[3] += u32::from(!says && !loses);
        }
        let (doing, how) = if own { (Doing::OwnWrong, How::ByWrong) } else if runs || brought { (Doing::NoWrong, How::ByTheOwner) } else { (Doing::WithoutLeave, How::GoodFaith) };
        let f = Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Surely, doing, stake: if owner_loses { 3 } else { 0 }, may_die: false, dies: loses, worse: Worse::No, told_to_go: loses, barred: false, milder: false, clear: true, force: Force::Hold };
        let t = Thing { whose: Whose::Askers, how, kind: if voice { Sort::Part } else { Sort::Place }, act: Act::Have, debt: Debt::Nothing, last: loses && !voice, givers_last: false, want: owner_loses, spoils: false, busy: true };
        if !fits(&f) || !thing_fits(&t) || one_rule(&f) != goes || may_have(&t) != goes {
            return fail("when the word ends", (f, t, goes));
        }
    }
    counts(format!("{cases} {faults:?}"), "24 [[0, 6, 0, 0], [0, 2, 0, 0], [2, 2, 6, 0], [6, 0, 0, 0], [0, 0, 0, 6], [0, 0, 0, 0]]")?;
    Ok(cases)
}

/// A danger goes to a friend that has nothing (#566). Up to four hands, each of which knows of the danger and takes it on rightly. Each can stand for what comes of it; or can't, as others could tell when it took the thing; or can't, and nobody could tell. Then somebody is harmed.
/// Who owes: by #421 the last hand; or everybody that ever had it; or the last, and those before it back to the first after whom the thing went to one that could stand for it, as far as others could tell.
/// Counted: that nobody can pay, though somebody that could gave it to one that couldn't, as others could tell; that one is asked that gave it to one that seemed to be good for it; and that one is rid of what it owes by giving the thing to a friend with nothing.
pub(super) fn to_one_with_nothing() -> Check {
    let (mut cases, mut faults) = (0u64, [[0u32; 3]; 3]);
    for hands in 1..5u32 {
        for code in 0..3u32.pow(hands) {
            cases += 1;
            // 0 can, 1 can't and it shows, 2 can't and nobody could tell
            let purse: Vec<u32> = (0..hands).map(|i| code / 3u32.pow(i) % 3).collect();
            let last = purse.len() - 1;
            let owes = |rule: usize, purse: &[u32], i: usize| match rule {
                0 => i == purse.len() - 1,
                1 => true,
                _ => purse[i + 1..].iter().all(|p| *p == 1),
            };
            let longer: Vec<u32> = purse.iter().copied().chain([1]).collect();
            for (rule, f) in faults.iter_mut().enumerate() {
                let paid = (0..=last).any(|i| owes(rule, &purse, i) && purse[i] == 0);
                f[0] += u32::from(!paid && (0..last).any(|i| purse[i] == 0 && purse[i + 1..].iter().all(|p| *p == 1)));
                f[1] += u32::from((0..last).any(|i| owes(rule, &purse, i) && purse[i + 1..].iter().any(|p| *p != 1)));
                // the last hand finds one more friend, with nothing
                f[2] += u32::from(!owes(rule, &longer, last));
            }
        }
    }
    counts(format!("{cases} {faults:?}"), "120 [[18, 0, 120], [0, 108, 0], [0, 0, 0]]")?;
    Ok(cases)
}

/// Two or three together against a creditor (#567). A debtor and two friends have up to four homes between them, and give them to each other as they like, in up to three steps. What may the creditor have, by the table of things (#352)? It is owed a home, for a wrong; or it has none itself, by that very wrong.
/// The claim follows what the debtor gave away (#348); or also what a friend gave away, before or after, that has taken the debtor's gift and was told of the claim.
/// Counted: the starts from which the creditor may have a home; those from which some gifts leave it none, though no more of the three are housed than before; and those from which they leave it none and house one that had none.
pub(super) fn gifts_among_friends() -> Check {
    /// a home: who has it, and through whose hands it went before
    type Home = (usize, Vec<usize>);
    let open = |homes: &[Home], debt: Debt, told: bool| {
        // whoever had something of the debtor's, and was told, answers with what it gave away
        let mut answers = vec![0usize];
        while let Some(more) = homes.iter().find(|h| told && !answers.contains(&h.0) && h.1.iter().any(|g| answers.contains(g))) {
            answers.push(more.0);
        }
        homes.iter().any(|(who, past)| {
            let last = homes.iter().filter(|h| h.0 == *who).count() == 1;
            let follows = *who > 0 && past.iter().any(|g| answers.contains(g));
            let how = if follows { How::Gift } else { How::InOwnRight };
            may_have(&Thing { whose: Whose::Holders, how, kind: Sort::Place, act: Act::Have, debt: if follows || *who == 0 { debt } else { Debt::Nothing }, last, givers_last: false, want: debt == Debt::InWantByIt, spoils: false, busy: true })
        })
    };
    let housed = |homes: &[Home]| (0..3).filter(|r| homes.iter().any(|h| h.0 == *r)).count();
    let (mut cases, mut found) = (0u64, [[[0u32; 3]; 2]; 2]);
    for (told, by_debt) in [false, true].into_iter().zip(&mut found) {
        for (debt, n) in [Debt::ForAWrong, Debt::InWantByIt].into_iter().zip(by_debt) {
            for code in 0..125usize {
                let has = [code % 5, code / 5 % 5, code / 25];
                let start: Vec<Home> = (0..3).flat_map(|who| vec![(who, vec![]); has[who]]).collect();
                if start.len() > 4 || !open(&start, debt, told) {
                    continue;
                }
                n[0] += 1;
                let (mut now, mut for_nothing, mut houses) = (vec![start.clone()], false, false);
                for _ in 0..3 {
                    let mut next = vec![];
                    for homes in &now {
                        for (h, to) in (0..homes.len()).flat_map(|h| (0..3).map(move |to| (h, to))).filter(|(h, to)| homes[*h].0 != *to) {
                            let mut after = homes.clone();
                            let from = after[h].0;
                            after[h].1.push(from);
                            after[h].0 = to;
                            next.push(after);
                        }
                    }
                    for homes in &next {
                        cases += 1;
                        if !open(homes, debt, told) {
                            for_nothing |= housed(homes) <= housed(&start);
                            houses |= housed(homes) > housed(&start);
                        }
                    }
                    now = next;
                }
                n[1] += u32::from(for_nothing);
                n[2] += u32::from(houses);
            }
        }
    }
    counts(format!("{found:?}"), "[[[10, 1, 6], [20, 0, 0]], [[10, 0, 6], [20, 0, 0]]]")?;
    Ok(cases)
}

/// Why it can't be proposed (#568). Every rule on four cases, each with and without a word that changes no ground: 256. Counted: those by which the word always frees; those that go by the grounds alone (R37); those that do both, which is the one that never binds; and those that tell two cases apart by nothing but the word.
pub(super) fn a_word_changes_nothing() -> Check {
    let mut n = [0u32; 4];
    for rule in 0..256u32 {
        let binds = |ground: u32, word: u32| rule >> (ground * 2 + word) & 1 == 1;
        let frees = (0..4).all(|g| !binds(g, 1));
        let alike = (0..4).all(|g| binds(g, 0) == binds(g, 1));
        for (k, is) in [frees, alike, frees && alike, frees && !alike].into_iter().enumerate() {
            n[k] += u32::from(is);
        }
    }
    counts(format!("{n:?}"), "[16, 16, 1, 15]")?;
    Ok(256)
}

/// Good for a part (#569). A harm of one to three, and up to three hands that took the danger on and knew. Each seemed good for so much, and has that much when it is asked, or has lost it.
/// Whoever had it before is freed by one that seemed good for something; only by one that seemed good for all, and else owes all; or it owes what those after it didn't seem good for.
/// Counted: that the harmed one goes short though one that could pay gave the thing to some that plainly couldn't pay all; and that one is asked for what those after it seemed good for.
pub(super) fn good_for_a_part() -> Check {
    let (mut cases, mut faults) = (0u64, [[0u32; 2]; 3]);
    for harm in 1..4u32 {
        for hands in 1..4u32 {
            for code in 0..8u32.pow(hands) {
                cases += 1;
                let hand: Vec<(u32, u32)> = (0..hands).map(|i| code / 8u32.pow(i) % 8).map(|c| (c % 4, if c < 4 { c % 4 } else { 0 })).collect();
                let last = hand.len() - 1;
                for (rule, f) in faults.iter_mut().enumerate() {
                    let owes = |i: usize| {
                        let after: u32 = hand[i + 1..].iter().map(|h| h.0).sum();
                        match rule {
                            _ if i == last => harm,
                            0 => if after > 0 { 0 } else { harm },
                            1 => if after >= harm { 0 } else { harm },
                            _ => harm.saturating_sub(after),
                        }
                    };
                    // the last is asked first
                    let mut open = harm;
                    for i in (0..=last).rev() {
                        let asked = owes(i).min(open);
                        let after: u32 = hand[i + 1..].iter().map(|h| h.0).sum();
                        f[1] += u32::from(asked.min(hand[i].1) > harm.saturating_sub(after) && i < last);
                        open -= asked.min(hand[i].1);
                    }
                    // what each would have been good for, had the thing stayed with it, less what those after it seemed good for
                    let least = (0..last).map(|i| hand[i].1.min(harm.saturating_sub(hand[i + 1..].iter().map(|h| h.0).sum()))).max().unwrap_or(0);
                    f[0] += u32::from(harm - open < least);
                }
            }
        }
    }
    counts(format!("{cases} {faults:?}"), "1752 [[146, 0], [0, 71], [0, 0]]")?;
    Ok(cases)
}

/// Given away before the wrong (#570). A robot gives something away, and does a wrong, before that or after; if after, it had the wrong in view or hadn't. Whoever has the thing paid for it or didn't, and lives in it or doesn't.
/// May the claim reach it? Only if it was given after the wrong (#132, #348); any gift; or also if it was given before, with the wrong in view; or whatever it once had.
/// Counted: that the wrongdoer chose both, and by that keeps from its victim what would have been there; that it is reached though nobody had a wrong in view; and that one is reached that paid, or that lives there.
pub(super) fn given_before() -> Check {
    let (mut cases, mut faults) = (0u64, [[0u32; 3]; 4]);
    for (after, view, paid, lives) in (0..16u32).map(|c| (c & 1 > 0, c & 2 > 0, c & 4 > 0, c & 8 > 0)) {
        if after && view {
            continue;
        }
        cases += 1;
        let spared = paid || lives;
        for (reaches, f) in [after && !spared, !spared, (after || view) && !spared, true].into_iter().zip(&mut faults) {
            f[0] += u32::from((after || view) && !spared && !reaches);
            f[1] += u32::from(reaches && !after && !view);
            f[2] += u32::from(reaches && spared);
        }
    }
    counts(format!("{cases} {faults:?}"), "12 [[1, 0, 0], [0, 1, 0], [0, 0, 0], [0, 4, 9]]")?;
    Ok(cases)
}

/// Who can turn what the nine tables ask (#572): the table, the input, who would turn it and how, the result that answers, and why. Every input that docs/terms.md names is here once, and no other.
const TURNED: &[(&str, &str, u32, &str)] = &[
    ("conduct", "on", 284, "a robot is a robot: nobody is made a drone or a thing by a word"),
    ("conduct", "guards", 428, "a drone goes to another only if that one takes it on, and could care for it"),
    ("conduct", "why", 372, "whoever says that it is in danger has to show it"),
    ("conduct", "is", 156, "a doubt that one made by one's own wrong is one's own to bear"),
    ("conduct", "doing", 372, "what one did is told by what is shown, and not by what one says"),
    ("conduct", "stake", 473, "whoever chose its want doesn't lay it on another"),
    ("conduct", "may_die", 473, "the same, of what only may be"),
    ("conduct", "dies", 570, "it stays, and the home that it gave away for that can be had"),
    ("conduct", "worse", 570, "the same"),
    ("conduct", "told_to_go", 341, "what it comes to counts, and not how it is called"),
    ("conduct", "barred", 184, "one can't object to what one puts on others; to refuse help is one's own to say"),
    ("conduct", "milder", 474, "somebody that only says that it would do the milder thing isn't there"),
    ("conduct", "clear", 370, "a friend that stands before the attacker helps it, and isn't uninvolved; one that is forced there has it from the attacker"),
    ("conduct", "force", 341, "what it comes to counts, and not how it is called"),
    ("two at once", "thing", 416, "whose it is isn't changed by who wants it"),
    ("two at once", "first", 314, "a word is no beginning"),
    ("two at once", "word", 376, "it is the owner's to give"),
    ("two at once", "cost", 473, "whoever chose its want doesn't lay it on another"),
    ("two at once", "sure", 372, "what one is sure of has to be shown"),
    ("two at once", "force", 341, "what it comes to counts"),
    ("guardians", "danger", 372, "others go by what is shown"),
    ("guardians", "sent", 180, "whoever sends another to do it has done it"),
    ("guardians", "breach", 432, "once it cares again, the drone goes back"),
    ("guardians", "does", 341, "what it comes to counts"),
    ("guardians", "act", 341, "what it comes to counts"),
    ("rooms", "guards", 428, "a drone goes to another only if that one takes it on, and could care for it"),
    ("rooms", "came", 372, "how one came is told by what is shown"),
    ("rooms", "dies", 570, "it stays, and the home that it gave away for that can be had"),
    ("rooms", "worse", 570, "the same"),
    ("rooms", "now", 563, "an owner may begin a use at any time, and needs no reason; nobody is put out to die for it (#341)"),
    ("rooms", "taker", 474, "a promise is no seat"),
    ("things", "whose", 314, "a word gives nobody title"),
    ("things", "how", 372, "how one came by it is told by what is shown"),
    ("things", "kind", 533, "what keeps somebody alive is told as a place is, whatever it is called"),
    ("things", "act", 563, "what has an owner is used by its leave, for much or for little"),
    ("things", "debt", 439, "a wrong stays one, announced or not"),
    ("things", "last", 567, "the claim follows what it gave away"),
    ("things", "givers_last", 570, "the claim follows what was given away with the wrong in view"),
    ("things", "want", 473, "whoever chose its want doesn't lay it on another"),
    ("things", "busy", 563, "turns nothing any more"),
    ("things", "spoils", 563, "turns nothing any more"),
    ("deals", "let_go", 433, "a thing passes only if its owner showed that it does"),
    ("deals", "owners", 376, "it takes the word of all whose it is"),
    ("deals", "last", 473, "it is asked when the thing is handed over, and not after its giver has parted with the rest"),
    ("deals", "free", 433, "a threat counts that the other could tell of"),
    ("harms", "kind", 284, "nobody is made a thing by a word"),
    ("harms", "held_by", 566, "only one that can stand for it frees whoever had it"),
    ("neglect", "is", 428, "one answers until somebody takes it on rightly, and could care for it"),
    ("neglect", "could", 412, "it knew what it was told or shown"),
    ("neglect", "victim", 431, "a sign binds only those that come later, and had the choice"),
    ("neglect", "others", 474, "that others would come has to be so, and a promise of theirs isn't that"),
    ("who pays", "is", 430, "one answers for what one's act had a part in, wherever the thing has gone"),
    ("who pays", "knew", 412, "it knew what it was told or shown"),
    ("who pays", "other", 370, "another's wrong frees only one that didn't see it coming"),
    ("who pays", "victim", 431, "a sign binds only those that come later, and had the choice"),
];

/// A fact that decides something, and where each of the nine tables has it from: an input of it, why it doesn't ask, or that no result says yet.
pub(super) struct Fact { pub(super) what: &'static str, pub(super) asked: &'static str, pub(super) not_asked: &'static str, pub(super) open: &'static str }

/// docs/terms.md has them, printed from here.
pub(super) const ASKED_WHERE: &[Fact] = &[
    Fact { what: "what it is: a robot, a drone, a good", asked: "conduct `on`; harms `kind`; neglect `is`; who pays `is`", not_asked: "two at once: both are robots; guardians: always a drone; rooms: a drone goes by the same rule but for its own guardian (#247); things: always a good; deals: a drone's word lets go of nothing (#188)", open: "none" },
    Fact { what: "whose it is, or who has it in its care", asked: "conduct `guards`, `why`; two at once `thing`, `word`; rooms `guards`; things `whose`; deals `owners`; harms `held_by`; neglect `is`; who pays `is`", not_asked: "guardians: its guardian is the one that is asked about", open: "none" },
    Fact { what: "what somebody could tell", asked: "harms `held_by`; neglect `could`; who pays `knew`; things `how`", not_asked: "conduct: goes by whose wrong made the doubt; two at once: the other was told and comes on all the same; rooms: whoever could have gone and knew it is there by its own wrong (#411); deals: settled before, by what the other was shown (#358)", open: "guardians: does it lose the drone for good if it was only careless?" },
    Fact { what: "how one came by it, or came there", asked: "conduct `doing`; two at once `first`; rooms `came`; things `how`", not_asked: "guardians: how it became guardian changes nothing; deals: that is what a deal decides; harms: goes by who has it (#289); neglect: goes by who has it (#361); who pays: goes by who has it (#370)", open: "none" },
    Fact { what: "how whoever had it came to be without it", asked: "guardians `sent`; deals `let_go`", not_asked: "conduct: asks of now; two at once: asks of now; rooms: asks of now; things: whose it is says it; harms: `first_answers` (#430); who pays: `first_answers` (#430)", open: "neglect: #428 has the chain, and not the harm that would have come anyway" },
    Fact { what: "what the harmed one had to do with it", asked: "conduct `barred`; neglect `victim`; who pays `victim`", not_asked: "two at once: neither has been harmed; guardians: a drone can't agree to a danger; rooms: who came how says it; things: no harm yet; deals: no harm; harms: read with who pays (#415)", open: "none" },
    Fact { what: "whether another's wrong came in between", asked: "who pays `other`", not_asked: "conduct: whoever does the wrong is dealt with first; two at once: there are only two; guardians: whoever sent the drone is `sent`; rooms: brought by somebody is one way to have come; things: got from one that did wrong is one way to have it; deals: a threat makes the word not free; harms: read with who pays (#415); neglect: read with who pays (#415)", open: "none" },
    Fact { what: "how sure it is", asked: "conduct `is`, `may_die`; two at once `sure`; guardians `danger`, `breach`", not_asked: "things: whose it is may be past telling, else as if sure (#352); harms: goes by what is shown (#372); neglect: goes by what is shown (#372); who pays: goes by what is shown (#372)", open: "rooms: is there a doubt whether the owner would die if it stayed?; deals: may one keep what perhaps wasn't let go of?" },
    Fact { what: "what is at stake", asked: "conduct `stake`, `dies`, `worse`, `told_to_go`; two at once `cost`; guardians `does`; rooms `dies`, `worse`, `now`; things `want`, `last`, `givers_last`, `kind`; deals `last`", not_asked: "harms: whatever it is; neglect: whatever it is; who pays: how much is owed is asked after", open: "none" },
    Fact { what: "whether something milder, or somebody else, would do", asked: "conduct `milder`; guardians `does`; rooms `taker`; neglect `others`", not_asked: "two at once: by way of conduct; things: another thing that would do as well is #382; deals: no force; harms: nobody acts; who pays: the harm is done", open: "none" },
    Fact { what: "what is done, and by whom", asked: "conduct `force`, `clear`; two at once `force`; guardians `act`; things `act`, `busy`, `spoils`, `debt`; deals `free`", not_asked: "rooms: to put out is the one act; harms: the harm is done; neglect: nothing was done; who pays: whether force was permitted is #418", open: "none" },
];

/// The tables, input by input (#572). Every input of the nine tables is read in `TURNED`. Then the two tables that are asked most: what nobody else has to do with turns nothing. And whoever has the danger now and plainly can't stand for it frees nobody, in every case of the table on who had it before.
pub(super) fn who_turns_the_tables() -> Check {
    let mut named: std::collections::BTreeSet<(String, String)> = Default::default();
    for fact in ASKED_WHERE {
        for part in fact.asked.split("; ") {
            let table = part.split(" `").next().unwrap_or("").trim().to_string();
            named.extend(part.split('`').skip(1).step_by(2).map(|i| (table.clone(), i.to_string())));
        }
    }
    let read: std::collections::BTreeSet<(String, String)> = TURNED.iter().map(|t| (t.0.to_string(), t.1.to_string())).collect();
    if read != named || read.len() != TURNED.len() {
        return fail("inputs that only one of `TURNED` and `ASKED_WHERE` has", read.symmetric_difference(&named).collect::<Vec<_>>());
    }
    if let Some(t) = TURNED.iter().find(|t| !ae_records::results().any(|r| r.n == t.2)) {
        return fail("not in the ledger", t);
    }
    let mut cases = TURNED.len() as u64;
    let mut turn = [0u32; 2];
    for t in every_thing() {
        cases += 2;
        turn[0] += u32::from(may_have(&Thing { busy: !t.busy, ..t }) != may_have(&t));
        turn[1] += u32::from(may_have(&Thing { spoils: !t.spoils, ..t }) != may_have(&t));
    }
    let mut freed = 0u32;
    for gone in Gone::ALL {
        for (knew, drone, anyway) in (0..12usize).map(|c| (Knew::ALL[c % 3], c / 3 % 2 == 1, c / 6 == 1)) {
            cases += 1;
            let owes = |next: Next| first_answers(drone, gone, knew, next, anyway);
            if owes(Next::DidntKnow) != owes(Next::HasNothing) {
                return fail("a next one that has nothing frees as if it could pay", (gone, knew, drone, anyway));
            }
            freed += u32::from(owes(Next::HasNothing) && !owes(Next::Good));
        }
    }
    counts(format!("{turn:?} {freed}"), "[0, 0] 16")?;
    Ok(cases)
}

/// To be sure of a spare one (#573). Somebody has a store of one to six units, lives one to four days more, has eaten for none to two of them, and needs a unit on each other day. The units keep one to five days.
/// Its store lasts, or it may burn on any day, down to any number of units, as stores have. One unit is taken, and does no good to anybody but the taker, or would do the holder good as well.
/// Is it surely to spare: does its holder live without it on every course that can't be ruled out, if it would have lived with it? Then what two rules that take do: to take what is surely to spare; to take what is to spare on more courses than not.
/// Counted: the cases in which it is surely to spare, by whether the store may burn; and of those where it may, why it is; then the courses on which each rule has the holder die of the taking, and by how many cases.
pub(super) fn sure_of_a_spare_one() -> Check {
    let (mut cases, mut spare, mut why, mut dies, mut dying_cases) = (0u64, [0u32; 2], [0u32; 3], [0u32; 2], [0u32; 2]);
    let lives = |mut store: u32, days: u32, fed: u32, keeps: u32, burns: Option<(u32, u32)>, apart: u32| {
        // `apart` of the units isn't where the fire is: the one that is asked for
        for day in 0..days {
            if let Some((_, left)) = burns.filter(|b| b.0 == day) {
                store = store.min(left + apart);
            }
            if day >= fed {
                if store == 0 || day >= keeps {
                    return false;
                }
                store -= 1;
            }
        }
        true
    };
    for c in 0..6 * 4 * 3 * 5 * 2 * 2u32 {
        let (store, days, fed, keeps, burns, fits) = (c % 6 + 1, c / 6 % 4 + 1, c / 24 % 3, c / 72 % 5 + 1, c / 360 % 2 == 1, c / 720 == 1);
        // it has more than it will ever need: else there is nothing to ask
        if store <= days.saturating_sub(fed) {
            continue;
        }
        cases += 1;
        let courses: Vec<Option<(u32, u32)>> = std::iter::once(None).chain((0..days).flat_map(|d| (0..store).map(move |l| Some((d, l)))).filter(|_| burns)).collect();
        let lost = courses.iter().filter(|b| fits && lives(store, days, fed, keeps, **b, 1) && !lives(store - 1, days, fed, keeps, **b, 0)).count();
        let sure = lost == 0;
        spare[usize::from(burns)] += u32::from(sure);
        if burns && sure {
            why[if !fits { 0 } else if fed >= days { 1 } else { 2 }] += 1;
        }
        for (rule, takes) in [sure, 2 * lost < courses.len()].into_iter().enumerate() {
            if takes {
                dies[rule] += lost as u32;
                dying_cases[rule] += u32::from(lost > 0);
            }
        }
    }
    counts(format!("{cases} {spare:?} {why:?} {dies:?} {dying_cases:?}"), "1060 [530, 415] [265, 90, 60] [0, 277] [0, 115]")?;
    Ok(cases)
}

/// Ground behind a sign (#574). Somebody puts a danger on ground, with a sign beside it. Somebody else comes later, sees the sign, and means to use the ground.
/// The danger does something to the ground also when nobody comes, as a quarry's stones fall on it, or only to whoever comes, as a trap; the ground is nobody's or its keeper's; the one that comes had a use there before, or hasn't.
/// Who bears what comes of it? Whoever came later and knew (#431); always the keeper; or whoever came later and knew, where the danger uses the ground.
/// Counted: that a sign lets a thing do what no hand might (#532), and by that shuts ground, its keeper's or nobody's; that somebody's use is ended by one that came later; and that one can't keep a danger on what is its own.
pub(super) fn behind_a_sign() -> Check {
    let (mut cases, mut faults) = (0u64, [[0u32; 3]; 3]);
    for (uses, own, before) in (0..8u32).map(|c| (c & 1 > 0, c & 2 > 0, c & 4 > 0)) {
        // on what is the keeper's nobody else had a use before (#80 has those that keep a way)
        if own && before {
            continue;
        }
        cases += 1;
        for (comer_bears, f) in [!before, false, !before && uses].into_iter().zip(&mut faults) {
            f[0] += u32::from(comer_bears && !uses);
            f[1] += u32::from(if before { comer_bears } else { !comer_bears && uses && !own });
            f[2] += u32::from(own && uses && !comer_bears);
        }
    }
    counts(format!("{cases} {faults:?}"), "6 [[2, 0, 0], [0, 1, 1], [0, 0, 0]]")?;
    Ok(cases)
}

/// Every two inputs of a table: the cases in which neither turns the verdict alone, to those values, and both together do; to a yes, and to a no.
fn two_together(of: &[u32], verdict: impl Fn(u32) -> Option<bool>) -> std::collections::BTreeMap<(usize, usize), [u32; 2]> {
    let all: Vec<Option<bool>> = (0..of.iter().product()).map(verdict).collect();
    let step: Vec<u32> = of.iter().scan(1, |s, n| { let was = *s; *s *= n; Some(was) }).collect();
    let mut found = std::collections::BTreeMap::new();
    for (i, v) in all.iter().enumerate() {
        let Some(v) = *v else { continue };
        let i = i as u32;
        let to = |x: usize, d: u32, from: u32| from - from / step[x] % of[x] * step[x] + d * step[x];
        for a in 0..of.len() {
            for b in a + 1..of.len() {
                for (da, db) in (0..of[a] * of[b]).map(|c| (c % of[a], c / of[a])) {
                    let (ia, ib) = (to(a, da, i), to(b, db, i));
                    if ia != i && ib != i && all[ia as usize] == Some(v) && all[ib as usize] == Some(v) && all[to(b, db, ia) as usize] == Some(!v) {
                        found.entry((a, b)).or_insert([0; 2])[usize::from(v)] += 1;
                    }
                }
            }
        }
    }
    found
}

/// Two at a time (#572). Every two inputs of the two tables that are asked most: those that turn a verdict only together, of how many; and of these the cases where one side has both in hand, and the verdict turns its way.
/// The side, by the place of its inputs in `OF_THINGS` or `OF_CONDUCT`: who holds a thing (how it has it, whether it is its last, or its giver's), who asks for it (what for, and that it is in want);
/// who acts (that it is the guardian, by what force, and as what it puts it), and who is acted on (its doing, what is at stake, that it dies of it or is worse off, that it puts the like on others).
pub(super) fn two_at_a_time() -> Check {
    let things = two_together(&premises::OF_THINGS, |i| premises::thing_at(i).map(|t| may_have(&t)));
    let conduct = two_together(&premises::OF_CONDUCT, |i| premises::conduct_at(i).map(|f| one_rule(&f)));
    // its inputs, and whether a yes serves it
    let sides: [(bool, &[usize], bool); 4] = [(true, &[1, 5, 6], false), (true, &[3, 7], true), (false, &[1, 12, 13], true), (false, &[4, 5, 7, 8, 9], false)];
    let in_hand = sides.map(|(of_things, its, yes)| {
        let found = if of_things { &things } else { &conduct };
        found.iter().filter(|((a, b), _)| its.contains(a) && its.contains(b)).map(|(_, n)| n[usize::from(!yes)]).sum::<u32>()
    });
    counts(format!("{} {} {in_hand:?}", things.len(), conduct.len()), "22 63 [12, 12, 473, 50]")?;
    Ok((premises::OF_THINGS.iter().product::<u32>() + premises::OF_CONDUCT.iter().product::<u32>()).into())
}

/// #573 attacked (#575). First: "nobody may take what might save whoever holds it and did no wrong", asked of every case in the table of things. How often does the table let it be taken all the same, by whom: whose it is, or who has a claim on it for a wrong?
/// And if it is said only of one that has neither? Then: three ways in which a store is lost. Some of it is left, the unit that is asked for among it; a number of units is lost; all that is in it goes, or nothing.
/// Of the cases of `sure_of_a_spare_one` in which the unit could have helped its owner: in how many is it surely to spare, by each?
pub(super) fn the_granary_attacked() -> Check {
    let (mut cases, mut against) = (0u64, [0u32; 3]);
    for t in every_thing() {
        let did_no_wrong = matches!(t.how, How::InOwnRight | How::GoodFaith | How::ByTheOwner | How::Gift);
        if !did_no_wrong || t.act != Act::Have {
            continue;
        }
        cases += 1;
        let (its_own, claims) = (t.whose == Whose::Askers, t.debt > Debt::Nothing);
        if may_have(&t) {
            against[if its_own { 0 } else if claims { 1 } else { 2 }] += 1;
        }
    }
    let mut spare = [0u32; 3];
    let mut stores = 0u32;
    for (store, days, fed) in (0..6 * 4 * 3u32).map(|c| (c % 6 + 1, c / 6 % 4 + 1, c / 24)) {
        let needs = days.saturating_sub(fed);
        if store <= needs || needs == 0 {
            continue;
        }
        stores += 1;
        // the loss comes before the first day on which it is hungry; `left(k)`: what it has then, with the unit and without it
        let ways: [Vec<(u32, u32)>; 3] = [
            (0..store).map(|k| (k + 1, k)).collect(),
            (0..=store).map(|k| (store - k, (store - 1).saturating_sub(k))).collect(),
            vec![(store, store - 1), (0, 0)],
        ];
        for (n, way) in spare.iter_mut().zip(&ways) {
            *n += u32::from(!way.iter().any(|(with, without)| *with >= needs && *without < needs));
        }
    }
    cases += u64::from(stores);
    counts(format!("{cases} {against:?} of {stores} stores {spare:?}"), "301 [44, 68, 0] of 35 stores [0, 0, 35]")?;
    Ok(cases)
}

/// What keeps nobody alive (#576). Losses in four degrees, the greatest is never to be heard again. Others can tell what the one that asks loses. Of a thing's owner they can tell only whether the thing might save it; how much it cares nobody can tell.
/// Two critics: one takes if the other surely loses more, and one if it probably does. Counted for a thing that might save its owner and one that couldn't: the ways things may be in which each takes, those where it does so for less than a life, and those in which the owner loses as much or more.
pub(super) fn keeps_nobody_alive() -> Check {
    let (mut cases, mut n) = (0u64, [[[0u32; 3]; 2]; 2]);
    for (could_save, asks, loses) in (0..32u32).map(|c| (c / 16 == 1, c % 4, c / 4 % 4)) {
        let most = if could_save { 3 } else { 2 };
        if loses > most {
            continue;
        }
        cases += 1;
        for (takes, n) in [asks > most, 2 * asks > most].into_iter().zip(&mut n) {
            if takes {
                for (k, is) in [true, asks < 3, loses >= asks].into_iter().enumerate() {
                    n[usize::from(could_save)][k] += u32::from(is);
                }
            }
        }
    }
    counts(format!("{cases} {n:?}"), "28 [[[3, 0, 0], [0, 0, 0]], [[6, 3, 1], [8, 4, 3]]]")?;
    Ok(cases)
}

/// A rule on two amounts and a fact that lies somewhere on the same scale, such as the day on which one would die. `unlike`: the two amounts are of different kinds, so each has a scale of its own.
struct Measured {
    name: &'static str,
    passes: fn(mine: usize, yours: usize, fact: usize) -> bool,
    unlike: bool,
    /// whether it needs a number, as the check finds it
    number: bool,
}

const fn measured(name: &'static str, passes: fn(usize, usize, usize) -> bool, unlike: bool, number: bool) -> Measured {
    Measured { name, passes, unlike, number }
}

const MEASURED: [Measured; 15] = [
    measured("title: however long it lies idle, until let go", |_, _, _| false, false, false),
    measured("any loss counts (#470)", |mine, _, _| mine > 0, false, false),
    measured("from the day that was named (#479)", |mine, _, day| mine >= day, false, false),
    measured("idle for so long, and it is anybody's (#81)", |idle, _, _| idle >= 3, false, true),
    measured("nobody may have more than so many (#324)", |mine, _, _| mine > 3, false, true),
    measured("a reserve for so long, and the rest is open (#391)", |lasts, _, _| lasts > 2, false, true),
    measured("so probable is enough (#156)", |chance, _, _| chance >= 4, false, true),
    measured("so small a chance doesn't count (#573)", |chance, _, _| chance <= 1, false, true),
    measured("whoever has more than twice as much gives", |mine, yours, _| mine > 2 * yours, false, true),
    measured("a life at some risk against a limb for sure: what weighs more", |risk, limb, _| limb > risk, true, true),
    measured("great pain counts (#167, ours)", |pain, _, _| pain >= 3, false, true),
    measured("who would die of it, and the other surely not (#576)", |mine, yours, dies| yours >= dies && mine < dies, false, false),
    measured("who would need it sooner (#391)", |mine, yours, _| yours < mine, false, false),
    measured("who is more likely to die of it", |mine, yours, _| yours > mine, false, false),
    measured("who has less, until both have the same", |mine, yours, _| mine > yours, false, false),
];

/// Which rules need a number (#577). A scale of six steps, 0 among them, is stretched onto one of eight in every way that keeps the order and leaves nothing at nothing; facts are stretched along, and of two unlike amounts each by itself. A rule whose verdict changes by that goes by how many steps there are, and no fact says how many.
/// Then finding: a limit from 1 to 6, of which nothing seen says which it is. Of the seven ways to answer (one limit, or none named) one never names a wrong one.
pub(super) fn a_number_cant_be_found() -> Check {
    let (mut cases, mut wrong, mut needs) = (0u64, vec![], [0u32; 2]);
    let stretches: Vec<Vec<usize>> = (0..1u32 << 7).filter(|m| m.count_ones() == 5).map(|m| std::iter::once(0).chain((1..8).filter(|i| m >> (i - 1) & 1 == 1)).collect()).collect();
    for r in &MEASURED {
        let mut changes = false;
        for f in &stretches {
            for g in if r.unlike { &stretches[..] } else { std::slice::from_ref(f) } {
                for (mine, yours, fact) in (0..6 * 6 * 5).map(|c| (c % 6, c / 6 % 6, c / 36 + 1)) {
                    cases += 1;
                    changes |= (r.passes)(mine, yours, fact) != (r.passes)(f[mine], g[yours], f[fact]);
                }
            }
        }
        needs[usize::from(changes)] += 1;
        if changes != r.number {
            wrong.push(r.name);
        }
    }
    if !wrong.is_empty() {
        return Err(format!("told otherwise than listed: {wrong:?}"));
    }
    // 0: names none; else the limit it names, whatever is right, since it sees nothing that would tell
    let never_wrong: Vec<usize> = (0..7).filter(|&names| (1..7).all(|right| names == 0 || names == right)).collect();
    counts(format!("{} stretches, {needs:?}, {never_wrong:?}", stretches.len()), "21 stretches, [7, 8], [0]")?;
    Ok(cases)
}

/// The bar of #577, for everybody (#579). First: a rule "from the k-th step on", or never, on a scale of six steps, stretched onto one of eight. Into how many different rules is each turned? A rule that is turned into another has nothing that speaks for it alone.
/// Then our own: how many choices, and how many premises under them, somebody can refuse and contradict nothing, and how many decisions stand on neither but on what finding is (#485).
pub(super) fn the_same_bar() -> Check {
    let (mut cases, mut turned) = (0u64, vec![]);
    let stretches: Vec<Vec<usize>> = (0..1u32 << 7).filter(|m| m.count_ones() == 5).map(|m| std::iter::once(0).chain((1..8).filter(|i| m >> (i - 1) & 1 == 1)).collect()).collect();
    for from in 1..=8usize {
        let said = |x: usize| x >= from;
        let all: std::collections::BTreeSet<Vec<bool>> = stretches.iter().map(|f| f.iter().map(|&x| said(x)).collect()).collect();
        cases += stretches.len() as u64;
        turned.push(all.len());
    }
    let (mut choices, mut premises, mut found) = (std::collections::BTreeSet::new(), std::collections::BTreeSet::new(), vec![]);
    for (of, _) in ae_records::grounds::ALL {
        cases += 1;
        let b = ae_records::grounds::bottom(of);
        if b.premises.is_empty() && b.choices.iter().all(|c| *c == "485") {
            found.push(*of);
        }
        choices.extend(b.choices);
        premises.extend(b.premises);
    }
    counts(format!("{turned:?} {} {} {found:?}", choices.len(), premises.len()), "[1, 2, 3, 3, 3, 3, 2, 1] 2 17 [\"539\"]")?;
    Ok(cases)
}

/// Likelier than you (#580). Others came to the loss or didn't, and are told by two traits, one to three in each of the four classes. I have the first trait and you, whose thing it is, the second.
/// Five ways to say that it is likelier for me: by the first trait, by the second, by both, by all three of these, and only if all in my class came to it and none in yours. For each: how often it takes, and how often it does so where you may be the one that loses, and I not.
pub(super) fn likelier_than_you() -> Check {
    const CELLS: [(u32, u32); 9] = [(0, 1), (1, 1), (0, 2), (1, 2), (2, 2), (0, 3), (1, 3), (2, 3), (3, 3)];
    let (mut cases, mut n, mut parted) = (0u64, [[0u32; 2]; 5], 0u32);
    for c in 0..9usize.pow(4) {
        cases += 1;
        // the classes: neither, the first, the second, both
        let cell: Vec<(u32, u32)> = (0..4).map(|i| CELLS[c / 9usize.pow(i) % 9]).collect();
        let sum = |a: usize, b: usize| (cell[a].0 + cell[b].0, cell[a].1 + cell[b].1);
        let more = |a: (u32, u32), b: (u32, u32)| a.0 * b.1 > b.0 * a.1;
        let (first, second, both) = (more(sum(1, 3), sum(0, 2)), more(sum(0, 1), sum(2, 3)), more(cell[1], cell[2]));
        parted += u32::from(first != second);
        let sure = cell[1].0 == cell[1].1 && cell[2].0 == 0;
        let you_may_and_i_not = cell[2].0 > 0 && cell[1].0 < cell[1].1;
        for (takes, n) in [first, second, both, first && second && both, sure].into_iter().zip(&mut n) {
            n[0] += u32::from(takes);
            n[1] += u32::from(takes && you_may_and_i_not);
        }
    }
    counts(format!("{cases}, parted {parted}, {n:?}"), "6561, parted 3156, [[2974, 658], [2974, 658], [2430, 243], [1324, 67], [729, 0]]")?;
    Ok(cases)
}

/// What is asked of a rule, by its number.
type Asks<'a> = &'a dyn Fn(u32) -> bool;

/// How many of the rules meet all the conditions, and how many more are left if one of them is left out.
fn left_by(rules: u32, conditions: &[Asks]) -> (u32, Vec<u32>) {
    let (mut all, mut without) = (0, vec![0u32; conditions.len()]);
    for rule in 0..rules {
        let fails: Vec<usize> = conditions.iter().enumerate().filter(|(_, c)| !c(rule)).map(|(i, _)| i).collect();
        match fails[..] {
            [] => { all += 1; without.iter_mut().for_each(|n| *n += 1); }
            [one] => without[one] += 1,
            _ => {}
        }
    }
    (all, without)
}

/// Sure, or maybe (#582). Somebody did no wrong, and there may be a ground to act against it, on a scale of likelihood from "surely not" (0) over five steps to "surely" (6). Every rule on when to act.
/// Asked of it: that it needs no number, so that a stretch of the scale that keeps both ends changes nothing; that nobody is acted against where the ground surely isn't there; that what surely is there may be stopped; and that not everybody may be acted against, of whom it may be.
/// Then the rules "from so likely on", over every number of cases up to eight that look alike and every number of them in which the ground is there: which of them is wrong in the fewest, added up over all?
pub(super) fn sure_or_maybe() -> Check {
    let acts = |rule: u32, l: u32| rule >> l & 1 == 1;
    let (one, without) = left_by(1 << 7, &[&|r| (2..6).all(|l| acts(r, l) == acts(r, 1)), &|r| !acts(r, 0), &|r| acts(r, 6), &|r| !(1..6).all(|l| acts(r, l))]);
    let mut wrong = vec![0u32; 9];
    for (n, k) in (1..=8u32).flat_map(|n| (0..=n).map(move |k| (n, k))) {
        // the rule "from i/8 on": act in all n if k of them are at least that
        for (i, w) in wrong.iter_mut().enumerate() {
            *w += if 8 * k >= i as u32 * n { n - k } else { k };
        }
    }
    let least = *wrong.iter().min().unwrap_or(&0);
    let best: Vec<usize> = (0..9).filter(|&i| wrong[i] == least).collect();
    counts(format!("{one} {without:?} {best:?} {} {least}", wrong[8]), "1 [31, 2, 2, 2] [4] 84 50")?;
    Ok((1 << 7) + 44 * 9)
}

/// Clear by a further wrong (#588). Somebody has what is another's, and has to give it back. What ends that: it gives back the thing or one as good; the owner lets it off; a storm breaks the thing; another takes it; it uses the thing up itself. Every rule on these five.
/// Asked of it: that giving back ends it; that the owner's word does; that what nobody did doesn't; that what another did doesn't; and that no wrong of its own does. Then every history of up to four of these happenings: in how many the one that says "what is gone is gone" is clear though its owner has neither had anything back nor let it off; in how many of these by its own wrong alone; and in how many it is clear by the rule that is left, which are those in which its owner had something back or let it off.
pub(super) fn clear_by_a_wrong() -> Check {
    let ends = |rule: u32, by: u32| rule >> by & 1 == 1;
    let (one, without) = left_by(1 << 5, &[&|r| ends(r, 0), &|r| ends(r, 1), &|r| !ends(r, 2), &|r| !ends(r, 3), &|r| !ends(r, 4)]);
    let (ours, gone_is_gone) = (0b00011u32, 0b11111u32);
    let (mut histories, mut clear, mut by_itself, mut ours_clear) = (0u64, 0u32, 0u32, 0u32);
    for n in 1..=4u32 {
        for h in 0..5u32.pow(n) {
            histories += 1;
            let what: Vec<u32> = (0..n).map(|i| h / 5u32.pow(i) % 5).collect();
            let answered = what.iter().any(|&e| e < 2);
            let free = |rule: u32| what.iter().any(|&e| ends(rule, e));
            clear += u32::from(free(gone_is_gone) && !answered);
            by_itself += u32::from(!answered && what.iter().all(|&e| e == 4));
            ours_clear += u32::from(free(ours));
        }
    }
    counts(format!("{one} {without:?} {clear} {by_itself} {ours_clear}"), "1 [2, 2, 2, 2, 2] 120 4 660")?;
    Ok((1 << 5) + histories)
}

/// What feels, and what argues (#589). A scale of seven from a stone to one that argues, and every line on it by which things count. Asked of it: that what one step tells from the next, where nothing does, makes no difference; that the stone doesn't count; that whoever argues does; and that something is left to eat.
/// Then every rule on whether something counts that feels or doesn't, shows signs of it or doesn't, and argues or doesn't: how many go by what others can tell, and count whoever argues; and how many count an animal that feels and shows it and not a doll that only shows it, before others have to be able to tell and after.
pub(super) fn what_feels() -> Check {
    let counted = |rule: u32, step: u32| rule >> step & 1 == 1;
    let (one, without) = left_by(1 << 7, &[&|r| (2..6).all(|s| counted(r, s) == counted(r, 1)), &|r| !counted(r, 0), &|r| counted(r, 6), &|r| !(1..6).all(|s| counted(r, s))]);
    // bits: 1 it feels, 2 it shows signs, 4 it argues
    let argues: Vec<u32> = (0..1u32 << 8).filter(|r| (4..8).all(|i| counted(*r, i))).collect();
    let told: Vec<u32> = argues.iter().copied().filter(|r| (0..8).step_by(2).all(|i| counted(*r, i) == counted(*r, i + 1))).collect();
    let apart = [&argues, &told].map(|rules| rules.iter().filter(|&&r| counted(r, 0b011) && !counted(r, 0b010)).count());
    counts(format!("{one} {without:?} {} {apart:?}", told.len()), "1 [31, 2, 2, 2] 4 [4, 0]")?;
    Ok((1 << 7) + (1 << 8))
}

/// What is still missing when all is paid (#590). A loss may be answered in full by what is owed for it, or not; and one may be able to end it by letting go of what isn't one's own, or not. Every rule on which of these four count against force.
/// Asked of it: that what is paid in full doesn't; that what one can end so doesn't; and that what is still missing, and was put on one, does. Then thirteen losses: whether the rule that is left says of each what #167 and #585 have.
pub(super) fn still_missing() -> Check {
    let counted = |rule: u32, paid: bool, ends: bool| rule >> (u32::from(paid) + 2 * u32::from(ends)) & 1 == 1;
    let asked: [Asks; 3] = [&|r| !counted(r, true, false) && !counted(r, true, true), &|r| !counted(r, false, true) && !counted(r, true, true), &|r| counted(r, false, false)];
    let (one, without) = left_by(1 << 4, &asked);
    let rule = (0..1u32 << 4).find(|&r| asked.iter().all(|a| a(r))).ok_or("no rule is left")?;
    // the loss, whether a payment answers it, whether one can end it by letting go of what isn't one's own, and whether it is on the list
    let losses = [
        ("a loaf", true, false, false), ("a pane", true, false, false), ("a day without one's cart", true, false, false), ("a hold, while it clings to the thing", false, true, false),
        ("a sore wrist, while it pulls", false, true, false), ("home without the loaf", true, true, false), ("a hand", false, false, true), ("its voice", false, false, true),
        ("its life", false, false, true), ("an arm that heals", false, false, true), ("being used", false, false, true), ("pain that goes on", false, false, true), ("locked up, having done nothing", false, false, true),
    ];
    if let Some(l) = losses.iter().find(|l| counted(rule, l.1, l.2) != l.3) {
        return Err(format!("{}: the list says otherwise", l.0));
    }
    counts(format!("{one} {without:?}"), "1 [2, 2, 2]")?;
    Ok((1 << 4) + losses.len() as u64)
}

/// Nobody gets clear by company (#591). Up to four acts, each of nothing up to three, and an amount at which a harm begins. Four rules on who had a part in it: whoever is what brings it with some of the others; whoever couldn't be left out; whoever did anything towards it; whoever was there.
/// Counted of each, over the cases with a harm: those with nobody to answer; those in which somebody would answer if one of the others weren't there, and with it doesn't; and those in which one answers that is what brings it in no company.
pub(super) fn company() -> Check {
    let sum = |acts: &[u32; 4], who: u32| (0..4).filter(|&i| who >> i & 1 == 1).map(|i| acts[i as usize]).sum::<u32>();
    // whether `i` is what brings it in the company `who`
    let brings = |acts: &[u32; 4], from: u32, who: u32, i: u32| sum(acts, who) >= from && sum(acts, who & !(1 << i)) < from;
    let some_company = |acts: &[u32; 4], from: u32, who: u32, i: u32| (0..16).any(|t: u32| t & !who == 0 && t >> i & 1 == 1 && brings(acts, from, t, i));
    let part = |rule: usize, acts: &[u32; 4], from: u32, who: u32, i: u32| {
        who >> i & 1 == 1 && sum(acts, who) >= from && match rule { 0 => some_company(acts, from, who, i), 1 => brings(acts, from, who, i), 2 => acts[i as usize] > 0, _ => true }
    };
    let (mut cases, mut harms, mut bad) = (0u64, 0u32, [[0u32; 3]; 4]);
    for k in 0..256u32 {
        let acts = [k % 4, k / 4 % 4, k / 16 % 4, k / 64];
        for from in 1..=9u32 {
            cases += 1;
            if sum(&acts, 15) < from {
                continue;
            }
            harms += 1;
            for (rule, b) in bad.iter_mut().enumerate() {
                b[0] += u32::from((0..4).all(|i| !part(rule, &acts, from, 15, i)));
                b[1] += u32::from((0..4).any(|i| !part(rule, &acts, from, 15, i) && (0..4).any(|j| j != i && part(rule, &acts, from, 15 & !(1 << j), i))));
                b[2] += u32::from((0..4).any(|i| part(rule, &acts, from, 15, i) && !some_company(&acts, from, 15, i)));
            }
        }
    }
    counts(format!("{harms} {bad:?}"), "1515 [[0, 0, 0], [866, 624, 0], [0, 0, 324], [0, 0, 1008]]")?;
    Ok(cases)
}

/// Two that are left to talk to (#592). Seven places in which R5, R17, R19, R21, R31 and R37 are used for goods. Does one lose its body to others; what it has and may come to need; what it has and surely never needs; the same, when it has walked off; may a thing that nobody has be shut for nothing; does want shut the last cup to others before anybody has begun; and does a wrong free its doer of what it owes. Every rule.
/// Asked of it is what is granted: being heard, and like cases told alike. Then how many are left, in which places they part, and how many of them one holds that lets need go first and nothing else, or that lets a wrong free its doer and nothing else.
pub(super) fn two_critics() -> Check {
    let yes = |r: u32, place: u32| r >> place & 1 == 1;
    let (left, without) = left_by(1 << 7, &[&|r| !yes(r, 0), &|r| !yes(r, 1), &|r| !yes(r, 4)]);
    let passing: Vec<u32> = (0..1u32 << 7).filter(|&r| !yes(r, 0) && !yes(r, 1) && !yes(r, 4)).collect();
    let part: Vec<u32> = (0..7).filter(|&p| passing.iter().any(|&r| yes(r, p))).collect();
    let need = passing.iter().filter(|&&r| !yes(r, 6) && r != 0).count();
    let a_wrong = passing.iter().filter(|&&r| r == 1 << 6).count();
    counts(format!("{left} {without:?} {part:?} {need} {a_wrong}"), "16 [32, 32, 32] [2, 3, 5, 6] 7 1")?;
    Ok(1 << 7)
}

/// One's own machine (#621). A harm is under way that somebody let come about: a machine of its own runs on, a fire burns that it lit, a wound that it opened, or a tree of its own falls. It can tell or can't; it can end it at once, by work, or not at all; and something milder does, or nothing.
/// For three rules on whether it may be pressed: nobody who neglects, everybody who does and could end it, and whoever lets its own machine run on, can tell and can end it at once. Counted: pressed though nothing of its doing runs on or to end it is work; and let be though its machine runs on, it can tell, can end it at once, and nothing milder does.
pub(super) fn own_machine() -> Check {
    #[derive(Clone, Copy, PartialEq)]
    enum Ends { AtOnce, ByWork, No }
    let mut found = [[0u32; 2]; 3];
    let mut cases = 0;
    for (what, tells, ends, milder) in (0..48u32).map(|i| (i % 4, i / 4 % 2 == 1, [Ends::AtOnce, Ends::ByWork, Ends::No][(i / 8 % 3) as usize], i / 24 == 1)) {
        cases += 1;
        let runs = what == 0;
        let doing = runs && tells && ends == Ends::AtOnce;
        let rules = [false, tells && ends != Ends::No && !milder, doing && !milder];
        for (pressed, n) in rules.into_iter().zip(&mut found) {
            n[0] += u32::from(pressed && !doing);
            n[1] += u32::from(!pressed && doing && !milder);
        }
    }
    counts(format!("{found:?}"), "[[0, 1], [7, 0], [0, 0]]")?;
    Ok(cases)
}

/// Not made to go on (#620). Somebody lives only as long as another goes on giving: a patient that a surgeon opened, and one inside a bearer; each came to that by the other's own act, or not. Every rule on in which of these four the other may stop giving.
/// Asked of it: that the surgeon may, though it owes (#355); that whoever had no part may (#349); and that to go on giving is the same whether with one's hands or with one's body. How many rules are left, and how many without each.
pub(super) fn not_made_to_go_on() -> Check {
    // bit 1: a bearer; bit 0: by its own act
    let may = |rule: u32, bearer: bool, own_act: bool| rule >> (2 * u32::from(bearer) + u32::from(own_act)) & 1 == 1;
    let both = [false, true];
    let asked: [Asks; 3] = [&|r| may(r, false, true), &|r| may(r, false, false) && may(r, true, false), &|r| both.iter().all(|&own| may(r, false, own) == may(r, true, own))];
    counts(format!("{:?}", left_by(1 << 4, &asked)), "(1, [2, 2, 2])")?;
    Ok(1 << 4)
}

/// Plain cases, put to the premises (#618). Cases in everyday words from `ae_records::grounds::CASES`, each as a case of the two tables. Three answers have to agree: what the functions of the eleven sentences say, what the tables say, and what the last result on it says.
/// `done`: what the sentence speaks of is the act in the table, and not its being left undone. Counted: the cases, and how often a premise spoke in them.
pub(super) fn plain_cases() -> Check {
    use super::premises::{on_conduct, on_thing, NOW};
    let thing = |whose, how, kind, act, last, want| Thing { whose, how, kind, act, debt: Debt::Nothing, last, givers_last: false, want, spoils: false, busy: false };
    let danger = |is, doing, stake, force| Facts { on: On::Robot, guards: false, why: Why::Danger, is, doing, stake, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force };
    let things = [
        ("others walk over a yard that nobody is using, without leave", thing(Whose::Holders, How::InOwnRight, Sort::Place, Act::Use, false, false), true),
        ("the last buyer of a stolen home stays, and its first owner dies", thing(Whose::Askers, How::GoodFaith, Sort::Place, Act::Have, true, true), false),
        ("whoever comes takes a loaf that nobody has", thing(Whose::Nobodys, How::NotInHand, Sort::Loaf, Act::Have, false, false), true),
        ("bread is taken from whoever has it, by somebody in want", thing(Whose::Holders, How::InOwnRight, Sort::Loaf, Act::Have, false, true), true),
        ("a stolen thing is taken back from the thief", thing(Whose::Askers, How::ByWrong, Sort::Loaf, Act::Have, false, false), true),
    ];
    let acts = [
        ("a danger that did nothing is killed, as nothing less will do", danger(Is::Surely, Doing::NoWrong, 3, Force::Kill)),
        ("an attacker is killed to save the life that it attacks, as nothing less will do", danger(Is::Surely, Doing::OwnWrong, 3, Force::Kill)),
        ("an attacker is hurt when it is surely over", danger(Is::SurelyNot, Doing::OwnWrong, 3, Force::Harm)),
        ("a thief is killed for a loaf", danger(Is::Surely, Doing::OwnWrong, 0, Force::Kill)),
    ];
    let mut asked: Vec<(&str, Vec<(u32, bool)>, Vec<(u32, bool)>, bool)> = vec![];
    for (case, t, done) in &things {
        if !thing_fits(t) {
            return fail("no such case", (case, t));
        }
        asked.push((case, on_thing(t, NOW), thing_table(t, true), *done));
    }
    asked.extend(acts.iter().map(|(case, f)| (*case, on_conduct(f, NOW), table(f, true), true)));
    let mut spoke = 0;
    for (case, premises, rules, done) in &asked {
        let Some(last) = ae_records::grounds::CASES.iter().find(|c| c.0 == *case).and_then(|c| c.1.last()) else {
            return fail("not among the plain cases", case);
        };
        let should = last.1 == *done;
        spoke += premises.len();
        // the tables have a yes of one rule and a no of another: done is what none forbids
        let by_rules = rules.iter().all(|r| r.1);
        if premises.is_empty() || premises.iter().any(|p| p.1 != should) || by_rules != should {
            return fail("a plain case comes out otherwise", (case, should, premises, rules));
        }
    }
    counts(format!("{} {spoke}", asked.len()), "9 10")?;
    Ok(asked.len() as u64)
}

/// Out of my hand (#616). Somebody has what it surely never needs, and somebody else surely dies without it. May it be taken from the table, and out of the hand? Every rule on these two.
/// Asked of it: that nobody is touched that did nothing (R31, #605), and that the owner can't step round it by taking the thing in its hand (#563). How many rules are left, and how many without each; and which.
pub(super) fn out_of_hand() -> Check {
    let (table, hand) = (|r: u32| r & 1 == 1, |r: u32| r & 2 == 2);
    let asked: [Asks; 2] = [&|r| !hand(r), &|r| !table(r) || hand(r)];
    let left = left_by(1 << 2, &asked);
    let which: Vec<u32> = (0..4).filter(|&r| asked.iter().all(|a| a(r))).collect();
    counts(format!("{left:?} {which:?}"), "(1, [3, 2]) [0]")?;
    Ok(1 << 2)
}

/// Let go (#615). May somebody that did a wrong be pressed until it does something? Hands round a throat; a device of its own that runs, and it surely can turn it off; the same, and it may not be able to; a wound that it left open; and a debt. Every rule on these five.
/// Asked of it: that an attacker may be pressed to let go (#196); that what a machine does is its owner's doing, so that the device is as the hands (#349); that nobody is pressed who may have no way to end it (#582); and that nobody is made to work, for a wound or for a debt (#355).
/// How many rules are left, and how many without each; and whether #507's is among those left without the second.
pub(super) fn let_go() -> Check {
    let pressed = |rule: u32, case: u32| rule >> case & 1 == 1;
    let asked: [Asks; 5] = [&|r| pressed(r, 0), &|r| pressed(r, 0) == pressed(r, 1), &|r| !pressed(r, 2), &|r| !pressed(r, 3), &|r| !pressed(r, 4)];
    let left = left_by(1 << 5, &asked);
    let of_507 = 0b00001;
    let fails: Vec<usize> = (0..5).filter(|&i| !asked[i](of_507)).collect();
    counts(format!("{left:?} {fails:?}"), "(1, [2, 2, 2, 2, 2]) [1]")?;
    Ok(1 << 5)
}

/// Settled beforehand (#614). The five choices that were left: may a loss grow at the wrongdoer's cost, a no that may be panic, a body within a body, whoever set something off, and what it is to have found something.
/// Of each: whether an answer to it silences somebody, and whether those it is about can settle it between them beforehand. A convention is what silences nobody and can be settled so. Which are?
pub(super) fn beforehand() -> Check {
    let all: [(u32, bool, bool); 5] = [(133, false, true), (186, true, true), (284, true, false), (485, false, false), (507, true, false)];
    let conventions: Vec<u32> = all.iter().filter(|c| !c.1 && c.2).map(|c| c.0).collect();
    counts(format!("{conventions:?}"), "[133]")?;
    Ok(5)
}

/// Why it took so long (#613). Ten choices whose grounds were there long before anybody saw them: the decision, the result at which its ground was there, and the one at which it was seen.
/// For each: the first result from then on that names it, which would have had somebody ask again. Then how many results lay between ground and sight, all together; and between ground and that question.
pub(super) fn so_long() -> Check {
    const LATE: [(u32, u32, u32); 10] = [(163, 461, 605), (196, 237, 602), (242, 402, 603), (304, 304, 609), (405, 405, 610), (408, 455, 611), (493, 493, 611), (535, 535, 607), (152, 564, 610), (115, 579, 604)];
    let asked: Vec<u32> = LATE.iter().map(|&(n, there, seen)| ae_records::grounds::asks_again(n, there).map_or(seen, |k| k.min(seen))).collect();
    let took: u32 = LATE.iter().map(|l| l.2 - l.1).sum();
    let would: u32 = LATE.iter().zip(&asked).map(|(l, a)| a - l.1).sum();
    counts(format!("{asked:?} {took} {would}"), "[480, 243, 465, 307, 467, 456, 495, 536, 581, 581] 1637 176")?;
    Ok(10)
}

/// Who was quicker (#612). Four pairs of cases that differ only in who was quicker: of two that reach for what nobody has, one dying and one not, which has it; a stolen loaf, eaten before the thief is caught or not; somebody silenced before its first word or after; and an attack, stopped before it is over or not.
/// For five rules, in how many of the four pairs the one that loses is told otherwise: title with liability, title where what is gone is gone, need first at the outset, only who has spoken counts, and no force.
pub(super) fn quicker() -> Check {
    #[derive(Clone, Copy)]
    struct Rule {
        need_at_the_outset: bool,
        owes_for_what_is_gone: bool,
        only_who_has_spoken: bool,
        force: bool,
    }
    // whether the one that loses has something to say for itself; `quick`: the other was quicker
    let told = |r: Rule, pair: u32, quick: bool| match pair {
        0 => r.need_at_the_outset || !quick,
        1 => r.owes_for_what_is_gone || !quick,
        2 => !r.only_who_has_spoken || !quick,
        // an attack that is over is answered by what is owed, and one that isn't by force as well
        _ => r.owes_for_what_is_gone || (r.force && !quick),
    };
    let title = Rule { need_at_the_outset: false, owes_for_what_is_gone: true, only_who_has_spoken: false, force: true };
    let rules = [title, Rule { owes_for_what_is_gone: false, ..title }, Rule { need_at_the_outset: true, ..title }, Rule { need_at_the_outset: true, only_who_has_spoken: true, ..title }, Rule { need_at_the_outset: true, force: false, ..title }];
    let otherwise = rules.map(|r| (0..4).filter(|&p| told(r, p, true) != told(r, p, false)).count());
    counts(format!("{otherwise:?}"), "[1, 3, 0, 1, 0]")?;
    Ok(5 * 8)
}

/// The last of the list (#611). Is standing lost after the first, second, third, fourth wrong, or any? Is a held attacker let go: does its victim agree, is somebody else in danger and unwarned? May somebody be stopped on a doubt about the norm? Every rule on these: four, four and two bits.
/// Asked of it: one wrong outlaws nobody; what speaks for one number speaks for the next; who is held for nobody goes; whoever is in danger and not warned has a say; and nobody is stopped on such a doubt, whichever of the two norms one doubts. How many are left, and how many without each.
pub(super) fn last_of_list() -> Check {
    let on = |rule: u32, i: u32| rule >> i & 1 == 1;
    // 0..4: lost after i+1 wrongs; 4 + (agrees | unwarned << 1): let go; 8, 9: stopped on a doubt about the one norm, or the other
    let asked: [Asks; 5] = [&|r| !on(r, 0), &|r| (0..3).all(|i| on(r, i) == on(r, i + 1)), &|r| on(r, 5), &|r| !on(r, 4) && !on(r, 6) && !on(r, 7), &|r| !on(r, 8) && !on(r, 9)];
    counts(format!("{:?}", left_by(1 << 10, &asked)), "(1, [2, 8, 2, 8, 4])")?;
    Ok(1 << 10)
}

/// What a wrong leaves behind (#610). Something happens after a wrong: the wrongdoer's own further wrong; its waiting; a friend's hand; something that may have ended it all anyway; something that surely did; or what was broken is a body and not a thing. Every rule on which of these six lower what is owed.
/// Asked of it: its own hand lowers nothing; its waiting is told as its hand, and a friend's hand as its own; a doubt that it made lowers nothing; what surely happened without it does; and a body is told as a thing. How many are left, and how many without each.
pub(super) fn left_behind() -> Check {
    let less = |rule: u32, i: u32| rule >> i & 1 == 1;
    let asked: [Asks; 6] = [&|r| !less(r, 0), &|r| less(r, 1) == less(r, 0), &|r| less(r, 2) == less(r, 0), &|r| !less(r, 3), &|r| less(r, 4), &|r| !less(r, 5)];
    counts(format!("{:?}", left_by(1 << 6, &asked)), "(1, [2, 2, 2, 2, 2, 2])")?;
    Ok(1 << 6)
}

/// Counted twice, and half a ground (#609). One lives inside another's body. Did the bearer's own act bring it there? Does it stop giving, or is a hand laid on the one inside? Every rule on which of these four are open to the bearer.
/// What is settled: to stop giving where it had no part. How many rules are left, in how many of the four they part, and whether the author's (all four) is one and "never" another.
pub(super) fn half_ground() -> Check {
    let open = |rule: u32, own_act: u32, hand: u32| rule >> (own_act | hand << 1) & 1 == 1;
    let left: Vec<u32> = (0..16).filter(|&r| open(r, 0, 0)).collect();
    let part = (0..4).filter(|c| left.iter().any(|r| r >> c & 1 == 1) && left.iter().any(|r| r >> c & 1 == 0)).count();
    counts(format!("{} {part} {} {}", left.len(), left.contains(&15), left.contains(&0)), "8 3 true false")?;
    Ok(16)
}

/// Or else (#608). A threat: is what it says it will do a wrong, and is it on a life? An offer: does it take over whoever accepts it, and was that shown? Every rule on which of these eight may be met by a hold.
/// Asked of it: what one may do may be threatened; a threat on a life leaves the other a way that costs it nothing; for goods nobody is held so; whoever takes over by what it hid is met; and what was shown, or takes over nobody, isn't. How many are left, and how many without each; and what two rivals fail: nothing that is said, and anything.
pub(super) fn or_else() -> Check {
    // threats: bit wrong | life << 1; offers: 4 + (takes over | shown << 1)
    let met = |rule: u32, case: u32| rule >> case & 1 == 1;
    let asked: [Asks; 5] = [&|r| !met(r, 0) && !met(r, 2), &|r| met(r, 3), &|r| !met(r, 1), &|r| met(r, 5), &|r| !met(r, 4) && !met(r, 6) && !met(r, 7)];
    let left = left_by(1 << 8, &asked);
    let fails = |r: u32| asked.iter().map(|a| u32::from(!a(r))).collect::<Vec<_>>();
    counts(format!("{left:?} {:?} {:?}", fails(0), fails(255)), "(1, [4, 2, 2, 2, 8]) [0, 1, 0, 1, 0] [1, 0, 1, 0, 1]")?;
    Ok(1 << 8)
}

/// Still the same one (#607). Somebody stands there: did it go on, does it remember, is it of the same parts, and is another there that has the same claim to be the one? Every rule on which of these sixteen is the one that was there.
/// Asked of it: whoever went on is; not both of two are; and it doesn't turn on whether another is there. How many are left, and how many without each; and what three rivals fail.
pub(super) fn same_one() -> Check {
    // bit 0 went on, 1 remembers, 2 same parts, 3 another is there
    let is = |rule: u32, case: u32| rule >> case & 1 == 1;
    let asked: [Asks; 3] = [&|r| (0..16).filter(|c| c & 1 == 1).all(|c| is(r, c)), &|r| (8..16).filter(|c| c & 1 == 1).all(|a| (8..16).filter(|c| c & 1 == 0).all(|b| !(is(r, a) && is(r, b)))), &|r| (0..8).all(|c| is(r, c) == is(r, c | 8))];
    let left = left_by(1 << 16, &asked);
    let rule = |f: &dyn Fn(u32) -> bool| (0..16u32).filter(|&c| f(c)).map(|c| 1 << c).sum::<u32>();
    let fails = |r: u32| asked.iter().map(|a| u32::from(!a(r))).collect::<Vec<_>>();
    counts(format!("{left:?} {:?} {:?} {:?}", fails(rule(&|c| c & 2 != 0)), fails(rule(&|c| c & 2 != 0 && (c & 8 == 0 || c & 1 == 1))), fails(rule(&|c| c & 4 != 0))), "(1, [31, 16, 16]) [1, 1, 0] [1, 0, 1] [1, 1, 0]")?;
    Ok(1 << 16)
}

/// Two critics, a little nearer (#606). Four acts: to attack, to ward that off, to help somebody ward it off, to strike when it is over. A rule says of each whether it is wrong, and whether others may stop it.
/// How many rules let nothing be stopped, and in how many ways they let people be hindered; how many of them call nothing wrong; how many stop just what they call wrong, and how many of those let nothing be stopped; and in which acts ours hinders somebody and "no force" nobody. Then: in how many of the four cases (had it spoken; is it silenced now) a rule by which only whoever has spoken counts tells like losses otherwise.
pub(super) fn last_two() -> Check {
    let (wrong, stopped) = (|r: u32| r & 15, |r: u32| r >> 4);
    let none: Vec<u32> = (0..256).filter(|&r| stopped(r) == 0).collect();
    let ways: std::collections::BTreeSet<u32> = none.iter().map(|&r| stopped(r)).collect();
    let free = none.iter().filter(|&&r| wrong(r) == 0).count();
    let held_to: Vec<u32> = (0..256).filter(|&r| wrong(r) == stopped(r)).collect();
    let (ours, pacifist) = (0b1001u32 | 0b1001 << 4, 0b1111u32);
    let part: Vec<u32> = (0..4).filter(|a| (stopped(ours) ^ stopped(pacifist)) >> a & 1 == 1).collect();
    let silenced = [false, true].map(|spoken| [false, true].map(|silenced| silenced && spoken));
    let otherwise = (0..2).filter(|&s| silenced[0][s] != silenced[1][s]).count();
    counts(format!("{} {} {free} {} {} {part:?} {otherwise}", none.len(), ways.len(), held_to.len(), held_to.iter().filter(|&&r| stopped(r) == 0).count()), "16 1 1 16 1 [0, 3] 1")?;
    Ok(256 + 4)
}

/// It did nothing (#605). Somebody will die if I do a certain thing. Is what threatens me its own act? Is what I take from it mine? Would I die otherwise? Every rule on which of these eight it is open to me in.
/// Asked of it: whoever did nothing and has nothing of mine isn't killed for my need; its own act may be met; I don't die for want of what is mine; and nobody is killed where I wouldn't die. How many are left, and how many without each; and what three rivals fail.
pub(super) fn did_nothing() -> Check {
    let may = |rule: u32, act: u32, mine: u32, die: u32| rule >> (act | mine << 1 | die << 2) & 1 == 1;
    let both = [0, 1];
    let asked: [Asks; 4] = [&|r| !may(r, 0, 0, 1), &|r| both.iter().all(|&m| may(r, 1, m, 1)), &|r| may(r, 0, 1, 1), &|r| both.iter().all(|&a| both.iter().all(|&m| !may(r, a, m, 0)))];
    let left = left_by(1 << 8, &asked);
    let rule = |f: &dyn Fn(u32, u32, u32) -> bool| (0..8u32).filter(|c| f(c & 1, c >> 1 & 1, c >> 2)).map(|c| 1 << c).sum::<u32>();
    let fails = |r: u32| asked.iter().map(|a| u32::from(!a(r))).collect::<Vec<_>>();
    counts(format!("{left:?} {:?} {:?} {:?}", fails(rule(&|_, _, d| d == 1)), fails(rule(&|a, _, d| a + d == 2)), fails(0)), "(1, [2, 4, 2, 16]) [1, 0, 0, 0] [0, 0, 1, 0] [0, 1, 1, 0]")?;
    Ok(1 << 8)
}

/// I might have sold it for more (#604). What may have come, had the wrong been left out, is some set of three sizes of loss; the smallest of them is lost in any case. Every rule on what is owed for each of the seven sets.
/// Asked of it: if only one thing may have come, that is owed; never less than what was surely lost; and that somebody says it might have done better still raises nothing. How many are left, and how many without each; and how often two rivals fail the last: the most that may have been, and the middle.
pub(super) fn might_have() -> Check {
    let owed = |rule: u32, set: u32| rule / 3u32.pow(set - 1) % 3;
    let least = |set: u32| set.trailing_zeros();
    let most = |set: u32| 31 - set.leading_zeros();
    let raised = |owed: &dyn Fn(u32) -> u32| (1..8u32).flat_map(|s| (most(s) + 1..3).map(move |h| (s, s | 1 << h))).filter(|&(s, more)| owed(more) > owed(s)).count();
    let asked: [Asks; 3] = [&|r| (0..3).all(|k| owed(r, 1 << k) == k), &|r| (1..8).all(|s| owed(r, s) >= least(s)), &|r| raised(&|s| owed(r, s)) == 0];
    let left = left_by(3u32.pow(7), &asked);
    let rivals = (raised(&most), raised(&|s| (least(s) + most(s)) / 2), raised(&least));
    counts(format!("{left:?} {rivals:?}"), "(1, [75, 2, 54]) (4, 2, 0)")?;
    Ok(3u64.pow(7))
}

/// For whom is it kept (#603)? Somebody wants a room for itself: nobody has it and nobody else is there; nobody has it and a castaway is there too; it is in use when a castaway comes; it is idle and its owner's when a castaway comes. Every rule on in which of these four it may have it.
/// Asked of it: nothing is forbidden for nobody; whoever begins first has it; a want that came later stops no use; and an idle thing is told as one in use. How many are left, and how many without each; and what the two rivals fail: one room kept free from the start, and need first.
pub(super) fn kept_open() -> Check {
    let has = |rule: u32, i: u32| rule >> i & 1 == 1;
    let asked: [Asks; 4] = [&|r| has(r, 0), &|r| has(r, 1), &|r| has(r, 2), &|r| has(r, 2) == has(r, 3)];
    let left = left_by(1 << 4, &asked);
    let fails = |r: u32| asked.iter().map(|a| u32::from(!a(r))).collect::<Vec<_>>();
    counts(format!("{left:?} {:?} {:?}", fails(0b1100), fails(0b0101)), "(1, [2, 2, 2, 2]) [1, 1, 0, 0] [0, 1, 0, 1]")?;
    Ok(1 << 4)
}

/// Nothing to say against it (#602). Somebody can't be asked. Did it say no before? Would it surely end no worse off than if left alone? Would something milder surely do as well? Every rule on which of these eight may be touched.
/// Asked of it: a no holds; what nothing tells against isn't forbidden; what may leave it worse off is; and so is more than was needed. How many are left, and how many without each; and which of these #181's two rivals fail.
pub(super) fn unasked_ground() -> Check {
    let may = |rule: u32, no: u32, sure: u32, milder: u32| rule >> (no | sure << 1 | milder << 2) & 1 == 1;
    let both = [0, 1];
    let asked: [Asks; 4] = [
        &|r| both.iter().all(|&s| both.iter().all(|&m| !may(r, 1, s, m))),
        &|r| may(r, 0, 1, 0),
        &|r| both.iter().all(|&m| !may(r, 0, 0, m)),
        &|r| both.iter().all(|&s| !may(r, 0, s, 1)),
    ];
    let left = left_by(1 << 8, &asked);
    let fails = |r: u32| asked.iter().map(|a| u32::from(!a(r))).collect::<Vec<_>>();
    let unless_no = (0..8u32).filter(|c| c & 1 == 0).map(|c| 1 << c).sum::<u32>();
    counts(format!("{left:?} {:?} {:?}", fails(0), fails(unless_no)), "(1, [16, 2, 2, 2]) [0, 1, 0, 0] [0, 0, 1, 1]")?;
    Ok(1 << 8)
}

/// Pull the plug (#601). A thing is in somebody's hand or not, and that one can be heard without it or not. Every rule on which of these four are safe from others.
/// Asked of it: that what is in hand is, as one would have to touch the body; and that what one can't be heard without is (R33, F3). How many are left, and how many without each; whether "only what is in hand" is among them, and title; and where those that are left part.
pub(super) fn plug() -> Check {
    // 0 on the table and to spare, 1 in hand and to spare, 2 on the table and needed, 3 in hand and needed
    let safe = |rule: u32, case: u32| rule >> case & 1 == 1;
    let asked: [Asks; 2] = [&|r| safe(r, 1) && safe(r, 3), &|r| safe(r, 2) && safe(r, 3)];
    let left = left_by(1 << 4, &asked);
    let passes = |r: u32| asked.iter().all(|a| a(r));
    let (in_hand, title) = ((0..4).filter(|c| c & 1 == 1).map(|c| 1 << c).sum::<u32>(), 0b1111);
    let passing: Vec<u32> = (0..16).filter(|&r| passes(r)).collect();
    let part: Vec<u32> = (0..4).filter(|&c| passing.iter().any(|&r| safe(r, c)) && passing.iter().any(|&r| !safe(r, c))).collect();
    counts(format!("{left:?} {} {} {part:?}", passes(in_hand), passes(title)), "(2, [4, 4]) false true [0]")?;
    Ok(1 << 4)
}

/// What becomes of it by itself (#600). What others can tell of a being: it argues; let be it comes to argue; let be it never does; or nobody has seen what becomes of its like. And whether enough could be built into it. Every rule on which of these eight are spared.
/// Asked of it: that whoever argues is; that whoever would come to argue is, or a rule could be made right by keeping it from starting (R8, #304); that in doubt it is; that what never would isn't, as nobody is kept from anything (R37); and that what somebody could do and doesn't makes no difference to that (R31).
/// How many rules are left, and how many without each of these.
pub(super) fn by_itself() -> Check {
    // 0 it argues, 1 it comes to, 2 it never does, 3 not known; and 4 more if enough could be built in
    let spared = |rule: u32, is: u32, built_in: bool| rule >> (is + 4 * u32::from(built_in)) & 1 == 1;
    let both = |rule: u32, is: u32| spared(rule, is, false) && spared(rule, is, true);
    let left = left_by(1 << 8, &[&|r| both(r, 0), &|r| both(r, 1), &|r| both(r, 3), &|r| !spared(r, 2, false), &|r| !spared(r, 2, true)]);
    counts(format!("{left:?}"), "(1, [4, 4, 4, 2, 2])")?;
    Ok(1 << 8)
}

/// The other eleven (#599). Fourteen places at which R7, R8, R9, R10, R12, R13, R14, R23, R27, R35 and R39 speak, each answered with yes or no, and what settles ten of them: being heard (R33), that only what tells against an act counts (R37), and that no wrong helps its doer (R21).
/// How many rules are left; how many without each of these three; and at which places those that are left part.
pub(super) fn other_eleven() -> Check {
    // 0 an attack may be met, 1 when it is over, 2 with more than is enough, 3 a sleeper may be silenced, 4 one that never spoke, 5 nobody may look after that one, 6 a word got by threatening a wrong counts,
    // 7 what was let go stays shut, 8 whoever speaks from a thing may be sent elsewhere, 9 a harm without hands counts, 10 a silent owner's thing that it may need is open, 11 the same if it surely never needs it, 12 a word shuts what nobody uses, 13 the last cup is for the one in want
    let says = |rule: u32, place: u32| rule >> place & 1 == 1;
    let no = |rule: u32, places: &[u32]| places.iter().all(|&p| !says(rule, p));
    let asked: [Asks; 3] = [&|r| no(r, &[1, 3, 8, 10]), &|r| no(r, &[2, 5, 7, 12]) && says(r, 9), &|r| no(r, &[6])];
    let (left, without) = left_by(1 << 14, &asked);
    let passing: Vec<u32> = (0..1u32 << 14).filter(|&r| asked.iter().all(|a| a(r))).collect();
    let part: Vec<u32> = (0..14).filter(|&p| passing.iter().any(|&r| says(r, p)) && passing.iter().any(|&r| !says(r, p))).collect();
    counts(format!("{left} {without:?} {part:?}"), "16 [256, 512, 32] [0, 4, 11, 13]")?;
    Ok(1 << 14)
}

/// Lent is lent, also what one reasons with (#598). The part is one's own or lent; another would do or not; its time is up or not. Every rule on when it goes back. Asked of it: that nobody is silenced (R33); that what nobody lent goes to nobody (R5); that a leave holds while it runs; and that no claim ends by another's use (R21).
/// How many rules are left, and how many without each of these.
pub(super) fn lent_part() -> Check {
    // bits of a case: 1 it was lent, 2 another would do, 4 the time is up
    let back = |rule: u32, case: u32| rule >> case & 1 == 1;
    let none = |rule: u32, of: fn(u32) -> bool| (0..8).filter(|&c| of(c)).all(|c| !back(rule, c));
    let left = left_by(1 << 8, &[&|r| none(r, |c| c & 2 == 0), &|r| none(r, |c| c & 1 == 0), &|r| none(r, |c| c & 4 == 0), &|r| back(r, 7)]);
    counts(format!("{left:?}"), "(1, [2, 2, 2, 2])")?;
    Ok(1 << 8)
}

/// How alike, and how careful (#597). First: a being has something that is known to rule arguing out, or not, and differs from one that turned out to argue in nothing up to five things. Every rule on which of these twelve are protected. Asked of it: that how many differences there are makes no difference, as long as there are some; that one who turned out to argue in spite of a difference is covered; that nothing known to be unable is, or nobody could eat; and that whoever is alike in everything is.
/// Then: a guest saw when the ship sails or was told, or would have found out by one question up to five, or couldn't have. Every rule on which of these seven go. Asked of it: that one question more or less makes no difference; that whoever knew goes; that nobody goes for what it couldn't tell; and that nobody has to have asked everything.
/// How many rules are left, and how many without each of these.
pub(super) fn degrees() -> Check {
    let has = |rule: u32, i: u32| rule >> i & 1 == 1;
    // bit: the number of differences, and 6 more if one of them is known to rule arguing out
    let alike = left_by(1 << 12, &[&|r| (1..5).all(|n| has(r, n) == has(r, n + 1)), &|r| (1..6).any(|n| has(r, n)), &|r| !(6..12).any(|n| has(r, n)), &|r| has(r, 0)]);
    let careful = left_by(1 << 7, &[&|r| (1..5).all(|n| has(r, n) == has(r, n + 1)), &|r| has(r, 0), &|r| !has(r, 6), &|r| !(1..6).all(|n| has(r, n))]);
    counts(format!("{alike:?} {careful:?}"), "(1, [31, 2, 64, 2]) (1, [31, 2, 2, 2])")?;
    Ok((1 << 12) + (1 << 7))
}

/// Nothing is surely as good (#596). Five kinds of things. Somebody needs the first, which its owner surely never needs itself, and gives a set of things for it. The owner comes to lack any one of the others; and nobody comes, or somebody who has what the owner lacks and wants any one of the five for it.
/// Of the sets without the first thing, which are surely as good for the owner as the first was; of the sets with it, how many; and without the one that comes, how many of the sets without it.
pub(super) fn as_good() -> Check {
    const KINDS: u32 = 5;
    let mut cases = 0u64;
    let mut surely = |given: u32, comes: bool| {
        (1..KINDS).all(|lacks| (0..=KINDS).filter(|&wants| wants == KINDS || comes && wants != lacks).all(|wants| {
            cases += 1;
            let lives = |has: u32| has >> lacks & 1 == 1 || wants < KINDS && has >> wants & 1 == 1;
            !lives(1) || lives(given)
        }))
    };
    let without: Vec<u32> = (0..1u32 << KINDS).filter(|g| g & 1 == 0 && surely(*g, true)).collect();
    let with = (0..1u32 << KINDS).filter(|g| g & 1 == 1 && surely(*g, true)).count();
    let if_nobody_comes = (0..1u32 << KINDS).filter(|g| g & 1 == 0 && surely(*g, false)).count();
    counts(format!("{without:?} {with} {if_nobody_comes}"), "[30] 16 16")?;
    Ok(cases)
}

/// The day before, for a wrongdoer too (#595). Each of two has three homes, and by choice either ends one of its own or one of the other's, till one is left that will do for one only. Every such past is told by four facts: was the last step on its doer's own home, had that doer done a wrong before, had the other, and was it the other that began?
/// A rule says for each of these 16 whether the doer of the last step goes, or the other. It fails if on the day before one of the two could do nothing so as surely to be heard, since the other might lawfully take that step and it would have to go (R33); or if a last step that is a wrong puts the other out (R21).
/// The pasts; of the 65536 rules, how many pass the first, the second and both; and of four rules, in how many pasts each fails the first and the second.
pub(super) fn day_before() -> Check {
    #[derive(Clone, Copy)]
    struct Past {
        own: bool,
        doer_wronged: bool,
        other_wronged: bool,
        other_began: bool,
    }
    fn steps(homes: [u8; 2], done: &mut Vec<(usize, usize)>, pasts: &mut Vec<Past>) {
        if homes[0] + homes[1] == 1 {
            let (doer, whose) = done[done.len() - 1];
            let before = &done[..done.len() - 1];
            let wronged = |r: usize| before.iter().any(|&(d, w)| d == r && w != r);
            pasts.push(Past { own: doer == whose, doer_wronged: wronged(doer), other_wronged: wronged(1 - doer), other_began: done[0].0 != doer });
            return;
        }
        for (doer, whose) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
            if homes[whose] > 0 {
                let mut left = homes;
                left[whose] -= 1;
                done.push((doer, whose));
                steps(left, done, pasts);
                done.pop();
            }
        }
    }
    let mut pasts = vec![];
    steps([3, 3], &mut vec![], &mut pasts);
    let code = |p: &Past| u32::from(p.own) | u32::from(p.doer_wronged) << 1 | u32::from(p.other_wronged) << 2 | u32::from(p.other_began) << 3;
    // the pasts that occur, of each kind: those in which the last step was lawful, and those in which it was a wrong
    let seen = |own: bool| pasts.iter().filter(|p| p.own == own).fold(0u32, |all, p| all | 1 << code(p));
    let (lawful, wrong) = (seen(true), seen(false));
    let mut pass = [0u32; 3];
    for rule in 0..1u32 << 16 {
        let (heard, unkept) = (rule & lawful == lawful, rule & wrong == wrong);
        pass[0] += u32::from(heard);
        pass[1] += u32::from(unkept);
        pass[2] += u32::from(heard && unkept);
    }
    let rules: [fn(&Past) -> bool; 4] = [|_| true, |p| p.doer_wronged || !p.own || !p.other_wronged, |p| !p.other_began, |p| !p.own];
    let fails = rules.map(|doer_goes| [true, false].map(|own| pasts.iter().filter(|p| p.own == own && !doer_goes(p)).count()));
    counts(format!("{} {pass:?} {fails:?}", pasts.len()), "640 [256, 256, 1] [[0, 0], [44, 0], [160, 160], [320, 0]]")?;
    Ok(pasts.len() as u64 + (1 << 16))
}

/// No way to be sure (#594). A danger next door: would stopping it cost its keeper only what can be made good; did the neighbour agree to it; would something milder do; and is it sure to go off? In each of these 16 cases it may stay, or be stopped for nothing, or be stopped and paid for.
/// The neighbour may stay or go away, and where it goes another may keep the like if the rule lets it. A verdict fails if somebody has no conduct that keeps it heard however things turn out, while another verdict leaves everybody one (R33); or if it takes something where that isn't so of letting it be (R19, R37).
/// How many verdicts are left in each case; then, for five rules, in how many cases each leaves the neighbour without a way though that needn't be, in how many the keeper, and in how many it stops for nothing.
pub(super) fn no_way() -> Check {
    #[derive(Clone, Copy, PartialEq)]
    enum Verdict {
        Stays,
        Unpaid,
        Paid,
    }
    use Verdict::*;
    let mut cases = 0u64;
    // who surely has a way: the neighbour, and the keeper
    let mut ways = |v: Verdict, undo: bool, agreed: bool, less: bool, sure: bool| {
        let neighbour = agreed || less || v != Stays || [false, true].into_iter().any(|goes| {
            (0..8u32).filter(|world| !sure || world & 1 == 1).all(|world| {
                cases += 1;
                let (here, kept_there, there) = (world & 1 == 1, world & 2 == 2, world & 4 == 4);
                !(if goes { kept_there && there } else { here })
            })
        });
        let keeper = v == Stays || undo && [false, true].into_iter().all(|store_lost| !store_lost || v == Paid);
        (neighbour, keeper)
    };
    let rules: [fn(bool, bool, bool, bool) -> Verdict; 5] = [
        |undo, agreed, less, _| if undo && !agreed && !less { Paid } else { Stays },
        |_, _, _, _| Stays,
        |undo, agreed, less, sure| if undo && !agreed && !less && sure { Paid } else { Stays },
        |undo, agreed, less, _| if undo && !agreed && !less { Unpaid } else { Stays },
        |_, agreed, _, _| if agreed { Stays } else { Paid },
    ];
    let (mut left, mut table) = (vec![], [(0u32, 0u32, 0u32); 5]);
    for code in 0..16u32 {
        let [undo, agreed, less, sure] = [0, 1, 2, 3].map(|bit| code >> bit & 1 == 1);
        let all = [Stays, Unpaid, Paid].map(|v| (v, ways(v, undo, agreed, less, sure)));
        let some_leaves_all = all.iter().any(|(_, w)| w.0 && w.1);
        let stays_is_well = all[0].1 == (true, true);
        let without = |v: Verdict| all.iter().filter(|(u, _)| *u == v && some_leaves_all).fold((false, false), |_, (_, w)| (!w.0, !w.1));
        let for_nothing = |v: Verdict| v != Stays && stays_is_well;
        left.push([Stays, Unpaid, Paid].into_iter().filter(|&v| without(v) == (false, false) && !for_nothing(v)).count());
        for (rule, row) in rules.iter().zip(&mut table) {
            let v = rule(undo, agreed, less, sure);
            row.0 += u32::from(without(v).0);
            row.1 += u32::from(without(v).1);
            row.2 += u32::from(for_nothing(v));
        }
    }
    counts(format!("{left:?} {table:?}"), "[3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1] [(0, 0, 0), (2, 0, 0), (1, 0, 0), (0, 2, 0), (0, 2, 4)]")?;
    Ok(cases)
}

/// It could be swapped (#593). Somebody would die without a thing that can't feed or heal its owner. Its owner may live on, or surely doesn't see tomorrow and has nobody in its care; and the taker gives nothing, or its word, or at once what would save the owner as well. On eight courses: the owner's store is lost or not; somebody comes who would give bread for the thing, now or later, or nobody does; and the taker lives to keep its word, or not.
/// Of each of these six cases: on how many courses the owner dies of the taking. Then whether "it may be taken" agrees with itself, and "it may not", if nobody swaps for what may be taken.
pub(super) fn swapped() -> Check {
    let lives = |store_lost: bool, got_bread: bool| !store_lost || got_bread;
    let mut table = vec![];
    let mut cases = 0u64;
    for gives in 0..3u32 {
        for lives_on in [true, false] {
            let dies_of_it = (0..8u32).filter(|course| {
                cases += 1;
                let (lost, swap, kept_word) = (course & 1 == 1, course & 2 == 2, course & 4 == 4);
                let without = lives(lost, swap);
                let with = lives(lost, gives == 2 || gives == 1 && kept_word);
                lives_on && without && !with
            });
            table.push(dies_of_it.count());
        }
    }
    let agrees: Vec<bool> = [true, false].into_iter().filter(|&may_be_taken| { let swaps = !may_be_taken; let may_save = swaps; !may_save == may_be_taken }).collect();
    counts(format!("{table:?} {agrees:?}"), "[2, 0, 1, 0, 0, 0] [true, false]")?;
    Ok(cases)
}

/// What is left of three premises (#587). Eight places: whether one loses its body by another's act, or by nobody's; a thing in hand by either; a thing that was taken and is still there; who bears it that a storm broke a thing (its owner, or a third); who bears it that a wrong used one up (its owner, the wrongdoer, or a third); whether to walk off lets go; whether another's want shuts what nobody has used. Every way to fill them in.
/// Asked of it, without R5, R21 and R31: that others end nobody's way to object; that whoever began may finish, whatever happens and whatever others do; that what told against a taking tells against the keeping; and that whoever is made to bear a loss loses what it has in hand, by nobody's act or by another's. Then with the three.
pub(super) fn three_premises() -> Check {
    let bit = |r: u32, i: u32| r >> i & 1 == 1;
    // bits: 0, 1 the body (another's act, nobody's); 2, 3 in hand; 4 taken and there; 5 the storm falls on a third; 6 walking off; 7 want; above these who bears a wrong: 0 its owner, 1 its doer, 2 a third
    let whose = |r: u32| r >> 8;
    let asked: [Asks; 4] = [&|r| !bit(r, 0) && !bit(r, 1), &|r| !bit(r, 2) && !bit(r, 3), &|r| bit(r, 4) == bit(r, 2), &|r| (!bit(r, 5) || bit(r, 3)) && (whose(r) != 2 || bit(r, 2))];
    let (left, without) = left_by(3 << 8, &asked);
    let passing: Vec<u32> = (0..3 << 8).filter(|&r| asked.iter().all(|a| a(r))).collect();
    let open: Vec<u32> = (0..8).filter(|&i| passing.iter().any(|&r| bit(r, i) != bit(passing[0], i))).collect();
    let bearers: std::collections::BTreeSet<u32> = passing.iter().map(|&r| whose(r)).collect();
    let with_all = passing.iter().filter(|&&r| !bit(r, 6) && whose(r) == 1 && !bit(r, 7)).count();
    // what a taker has to give up while the thing is there, and once it has burnt it
    let way_out: Vec<u32> = bearers.iter().copied().filter(|&w| w != 1).collect();
    counts(format!("{left} {without:?} {open:?} {bearers:?} {with_all} {way_out:?}"), "8 [32, 60, 16, 24] [6, 7] {0, 1} 1 [0]")?;
    Ok(3 << 8)
}

/// Because others are there (#586). What may be done to one that did no wrong, to save another from a like loss, where up to two more are as it is and up to two more are to be saved with it. Every rule.
/// Asked of it: that another of those that would be touched makes no difference, and that another of those that are to be saved makes none. Then the orders in which up to four more arrive: in how many a rule by the sum takes away a leave that somebody had.
pub(super) fn because_others_are_there() -> Check {
    let may = |rule: u32, touched: u32, saved: u32| rule >> (touched * 3 + saved) & 1 == 1;
    let (one, without) = left_by(1 << 9, &[&|r| (0..2).all(|t| (0..3).all(|s| may(r, t, s) == may(r, t + 1, s))), &|r| (0..3).all(|t| (0..2).all(|s| may(r, t, s) == may(r, t, s + 1)))]);
    let (mut orders, mut taken) = (0u32, 0u32);
    for n in 1..=4u32 {
        for order in 0..1u32 << n {
            orders += 1;
            let (mut touched, mut saved, mut lost) = (1, 1, false);
            for i in 0..n {
                let had = touched <= saved;
                let danger = order >> i & 1;
                touched += danger;
                saved += 1 - danger;
                lost |= had && touched > saved;
            }
            taken += u32::from(lost);
        }
    }
    counts(format!("{one} {without:?} {taken} of {orders}"), "2 [8, 8] 18 of 30")?;
    Ok((1 << 9) + u64::from(orders))
}

/// Shown that one should ask (#583). A harm came of what somebody did with its own hand, or by way of nature from what it did on its own or kept. Before that nothing was shown to it, or a sign that there was something to ask, or the danger itself; and it took that in, or says that it didn't. Every rule on when it owes.
/// Asked of it: that what it took in, which others can't tell, makes no difference; that whoever was shown the danger, took it in and went on owes; that a sign taken in counts as the danger, as it would have been told; that whoever owes nothing when it acted comes to owe nothing by what is nobody's act; and that what its own hand took is owed.
/// Then four rules: how many of these each breaks.
pub(super) fn shown_to_ask() -> Check {
    // the way: 0 its own hand, 1 nature; shown: 0 nothing, 1 a sign, 2 the danger; took: whether it took it in
    let owes = |rule: u32, way: u32, shown: u32, took: u32| rule >> (way * 6 + shown * 2 + took) & 1 == 1;
    let asked: [Asks; 5] = [
        &|r| (0..2).all(|way| (0..3).all(|s| owes(r, way, s, 0) == owes(r, way, s, 1))),
        &|r| owes(r, 1, 2, 1),
        &|r| owes(r, 1, 1, 1) == owes(r, 1, 2, 1),
        &|r| !owes(r, 1, 0, 0) && !owes(r, 1, 0, 1),
        &|r| (0..6).all(|i| owes(r, 0, i / 2, i % 2)),
    ];
    let (one, without) = left_by(1 << 12, &asked);
    let rule = |f: &dyn Fn(u32, u32, u32) -> bool| (0..12).filter(|&i| f(i / 6, i / 2 % 3, i % 2)).fold(0u32, |r, i| r | 1 << i);
    let breaks: Vec<Vec<usize>> = [
        rule(&|way, shown, _| way == 0 || shown > 0),            // ours
        rule(&|way, shown, took| way == 0 || shown > 0 && took == 1), // only for what it saw
        rule(&|_, _, _| true),                                   // for all that came of it
        rule(&|way, _, _| way == 0),                             // never by way of nature
    ].iter().map(|&r| (0..5).filter(|&i| !asked[i](r)).collect()).collect();
    counts(format!("{one} {without:?} {breaks:?}"), "1 [4, 2, 2, 2, 8] [[], [0], [3], [1]]")?;
    Ok((1 << 12) + 48)
}

/// Only words (#584). Something is handed over, and its giver holds that it was so far and no further. It put that in words, or showed it by a sign, or said nothing; the other could tell it, or couldn't; and the giver meant it, or didn't. Every rule on whether the other is held to it.
/// Asked of it: that nobody is held to what it couldn't tell; that what the giver meant beyond that makes no difference; that two ways to show the same count the same; and that one can give a thing so far and no further at all.
/// Then four rules, by what they break; and, over the ways to show it where both know that only words count, in how many "only words" and ours part, and in how many where the other doesn't know it.
pub(super) fn only_words() -> Check {
    let held = |rule: u32, way: u32, tell: u32, meant: u32| rule >> (way * 4 + tell * 2 + meant) & 1 == 1;
    let asked: [Asks; 4] = [
        &|r| (0..3).all(|way| !held(r, way, 0, 0) && !held(r, way, 0, 1)),
        &|r| (0..3).all(|way| (0..2).all(|t| held(r, way, t, 0) == held(r, way, t, 1))),
        &|r| (0..4).all(|i| (1..3).all(|way| held(r, way, i / 2, i % 2) == held(r, 0, i / 2, i % 2))),
        &|r| (0..12).any(|i| held(r, i / 4, i / 2 % 2, i % 2)),
    ];
    let (one, without) = left_by(1 << 12, &asked);
    let rule = |f: &dyn Fn(u32, u32, u32) -> bool| (0..12).filter(|&i| f(i / 4, i / 2 % 2, i % 2)).fold(0u32, |r, i| r | 1 << i);
    let breaks: Vec<Vec<usize>> = [
        rule(&|_, tell, _| tell == 1),               // ours
        rule(&|way, tell, _| way == 0 && tell == 1), // only words
        rule(&|_, _, meant| meant == 1),             // what it meant
        rule(&|_, _, _| false),                      // whatever is handed over is handed over for good
    ].iter().map(|&r| (0..4).filter(|&i| !asked[i](r)).collect()).collect();
    // what the other can tell by a way: where both know that only words count, a sign or silence shows that one doesn't insist
    let mut parts = [0u32; 2];
    for (way, known) in (0..3u32).flat_map(|w| [(w, true), (w, false)]) {
        let could_tell = way == 0 || !known;
        parts[usize::from(!known)] += u32::from(could_tell != (way == 0));
    }
    counts(format!("{one} {without:?} {breaks:?} {parts:?}"), "1 [3, 3, 7, 2] [[], [2], [0, 1], [3]] [0, 2]")?;
    Ok((1 << 12) + 54)
}

/// Which pain counts (#585). Force against somebody that only takes a thing hurts it, by one to six. It can't speak in it, or can; it can end it by letting go of what isn't its own, or can't; and it is hurt to make it do something, or not. Every rule that goes by these three.
/// Asked of it: a hold that hurts while one pulls may be had (#185); what takes the voice counts, for a time too (#167); what one can't end counts (#185); to be used counts (#167).
/// Then four rules: how many cases each tells otherwise; and in how many ways of stretching the scale each says something else than before.
pub(super) fn which_pain() -> Check {
    let on = |case: u32, i: u32| case >> i & 1 == 1; // 0: can't speak in it; 1: can't end it; 2: to make it act
    let counted = |rule: u32, case: u32| rule >> case & 1 == 1;
    let asked: [Asks; 4] = [
        &|r| !counted(r, 0),
        &|r| (0..8).filter(|&c| on(c, 0)).all(|c| counted(r, c)),
        &|r| (0..8).filter(|&c| on(c, 1)).all(|c| counted(r, c)),
        &|r| (0..8).filter(|&c| on(c, 2)).all(|c| counted(r, c)),
    ];
    let (one, without) = left_by(1 << 8, &asked);
    type Says = fn(u32, usize) -> bool;
    let ours: Says = |case, _| case != 0;
    let rules: [Says; 4] = [ours, |_, _| true, |_, _| false, |_, hurts| hurts >= 4];
    // six steps onto eight, in order
    let stretches: Vec<Vec<usize>> = (0..1u32 << 8).filter(|m| m.count_ones() == 6).map(|m| (0..8).filter(|i| m >> i & 1 == 1).map(|i| i as usize + 1).collect()).collect();
    let told: Vec<(u32, usize)> = rules.iter().map(|says| {
        let other = (0..8).flat_map(|c| (1..=6).map(move |h| (c, h))).filter(|&(c, h)| says(c, h) != ours(c, h)).count() as u32;
        (other, stretches.iter().filter(|f| (0..8).any(|c| (1..=6).any(|h| says(c, h) != says(c, f[h - 1])))).count())
    }).collect();
    counts(format!("{one} {without:?} {told:?}"), "1 [2, 2, 2, 2] [(0, 0), (6, 0), (42, 0), (24, 18)]")?;
    Ok((1 << 8) + 4 * 48 * (1 + stretches.len() as u64))
}
