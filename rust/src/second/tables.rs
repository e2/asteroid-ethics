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
pub(super) fn guarded(danger: u8, sent: bool, breach: u8, does: u32, act: u32) -> bool {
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
pub(super) fn guardians_together() -> Check {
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
pub(super) struct Facts {
    /// what is acted on: 0 a robot, 1 a drone, 2 a thing
    pub(super) on: u8,
    /// whoever acts is its guardian (drones)
    pub(super) guards: bool,
    /// why: 0 it is a danger, 1 it is at a thing of whoever acts (for a thing: it is to be used), 2 for its own sake
    pub(super) why: u8,
    /// that this is so: 0 surely now, 1 there is a doubt that a wrong of its own made, or a pause, 2 a doubt that no wrong made, 3 surely not
    pub(super) is: u8,
    /// whose doing: 0 its own wrong, 1 no wrong of its own; for being at a thing also 2 an act without leave that isn't its wrong; for a danger 2 is open
    pub(super) doing: u8,
    /// what would surely be lost otherwise: 0 goods, 2 a function of a body, 3 a life
    pub(super) stake: u8,
    /// whoever acts may, but not surely, die otherwise (at a thing only)
    pub(super) may_die: bool,
    /// it would die by it; and it may (1), or surely would (2), be left worse than without the act that brought it there
    pub(super) dies: bool,
    pub(super) worse: u8,
    /// it refused, or puts the like on others itself
    pub(super) barred: bool,
    /// something milder does as well, a taker among them
    pub(super) milder: bool,
    /// nobody uninvolved is left worse off
    pub(super) clear: bool,
    /// 0 hold, put out or put aside, and for a thing: use without spoiling; 1 hold for good, and for a thing: use it up; 2 harm; 3 kill
    pub(super) force: u8,
}

/// What each rule on conduct says of a situation, in its own words and wherever these apply. `mended`: #226 as amended by #248.
pub(super) fn table(f: &Facts, mended: bool) -> Vec<(u32, bool)> {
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
pub(super) fn one_rule(f: &Facts) -> bool {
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
pub(super) fn one_table() -> Check {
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
pub(super) struct Rivals {
    pub(super) thing: u8,
    pub(super) first: u8,
    pub(super) word: u8,
    pub(super) cost: u8,
    pub(super) sure: bool,
    pub(super) force: u8,
}

/// The table of #248 asked about the other, that was told and comes on all the same; nothing if the other does nothing that is forbidden.
pub(super) fn against_rival(r: &Rivals) -> bool {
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
