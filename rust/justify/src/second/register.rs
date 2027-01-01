//! Every decision, in one place (#515): what we hold, whether it is in use, whether the model would be another without it, and which of the six priorities its rival gives up. The list itself is in `rust/records/src/decisions.rs`, **and that is what counts.** docs/decisions.md and docs/register.md are printed, and a test fails if either says otherwise.
//!
//! To add a decision: an entry there, and a row in `decided.rs` (or in `ELSEWHERE` there). Then `ae records write` prints the pages again.

use super::*;
use super::decided::{decided, turning, worlds, F};
use std::collections::{BTreeMap, BTreeSet};
use Priority::*;
use Use::*;
use Weight::*;

pub(super) use ae_records::decision::{Priority, Use, Weight};

/// Each priority in a sentence, and the premises of the ledger that say it.
const PRIORITIES: [(Priority, &str, &str); 6] = [
    (Heard, "Nobody's way to object is ended by another's act: not its body, its voice or its life.", "R33, R18, R13, R20"),
    (Own, "What one rightly began is one's own until one lets it go, by one's own word or hand.", "R17, R19, R5, R24, R35"),
    (Acts, "Everybody answers for its own acts, and nobody for what it had no part in. A wrong gives its doer nothing, and takes no claim from anybody else.", "R31, R21, R15, R7, R7″"),
    (Told, "Only what others can tell counts.", "R25"),
    (Least, "Nothing is forbidden for nothing, and no force goes further than it has to.", "R17, R19, R27, R30, R26"),
    (Same, "What counts, counts the same, whoever it is and whenever.", "R37, R23, R39"),
];

type Entry = (&'static str, Use, Weight, &'static [Priority], &'static str);

static REGISTER: std::sync::LazyLock<Vec<Entry>> = std::sync::LazyLock::new(|| ae_records::decisions::ALL.iter().map(|d| (d.of, d.is, d.weight, d.serves, d.short)).collect());

/// The priority that a fact belongs to, and whether it tells against *it* there (true) or for it. If a decision turns on a fact the other way round, or on one that is here with none, it is at odds with the rest.
const OF_FACTS: &[(F, Option<(Priority, bool)>)] = &[
    (F::grave, Some((Heard, false))),
    (F::o_grave, Some((Heard, true))),
    (F::undo, Some((Heard, true))),
    (F::turns, Some((Heard, true))),
    (F::first, Some((Own, false))),
    (F::o_first, Some((Own, true))),
    (F::let_in, Some((Own, false))),
    (F::o_agreed, Some((Own, false))),
    (F::says_no, Some((Own, false))),
    (F::let_go, Some((Own, true))),
    (F::agreed, Some((Own, true))),
    (F::over, Some((Own, true))),
    (F::did, Some((Acts, true))),
    (F::wrong, Some((Acts, true))),
    (F::going, Some((Acts, true))),
    (F::meant, Some((Acts, true))),
    (F::saw, Some((Acts, true))),
    (F::could, Some((Acts, true))),
    (F::avert, Some((Acts, true))),
    (F::keeps, Some((Acts, true))),
    (F::third, Some((Acts, false))),
    (F::can_pay, Some((Acts, false))),
    (F::o_part, Some((Acts, false))),
    (F::o_knew, Some((Acts, false))),
    (F::o_paid, Some((Acts, true))),
    (F::showed, Some((Told, true))),
    (F::shown, Some((Told, false))),
    (F::sure, Some((Told, true))),
    (F::less, Some((Least, false))),
    (F::idle, Some((Least, true))),
    (F::spare, Some((Least, true))),
    (F::o_back, Some((Least, true))),
    // want, short of life and voice: no decision turns on it
    (F::o_wants, None),
    (F::gave_up, Some((Own, false))),
];

/// Decisions in which a fact tells the other way, each with the reason. Whatever isn't here fails the check.
const OTHER_WAY: &[(&str, F, &str)] = &[
    ("#146", F::says_no, "it was asked to stand down, and to refuse that tells others something"),
    ("#170", F::says_no, "it was asked to show something, and the same"),
    ("#171", F::sure, "what is sure there is that the milder thing does, which tells for it"),
    ("#348", F::third, "the somebody else is the debtor, and the thing came from it"),
    ("#349", F::keeps, "in hand is what it was given already, which is its own"),
    ("#352 (1)", F::third, "as in #348"),
    ("#399", F::sure, "what is sure there is that the use would have ended anyway"),
    ("#405 (2)", F::sure, "the same"),
    ("#460", F::keeps, "to have the drone in hand is to have begun, and no wrong"),
    ("#467", F::keeps, "to have the home in hand is to have begun"),
    ("#478", F::o_paid, "whoever threatened has paid the victim already, so nothing is left to pay"),
    ("#570", F::third, "the somebody else is the giver, and it saw its own wrong coming"),
];

fn number(s: &str) -> &str {
    let s = s.trim_start_matches(['#', '|', ' ']);
    &s[..s.bytes().take_while(u8::is_ascii_digit).count()]
}

/// The rows of a table in a page, by what stands in their first column.
fn first_column(page: &str) -> impl Iterator<Item = &str> {
    page.lines().filter_map(|l| l.strip_prefix("| #")?.split(" |").next())
}

pub(super) struct Read { pub(super) page: Vec<String>, cases: u64 }

pub(super) fn read() -> Result<Read, String> {
    const LIST: &str = include_str!("../../../../docs/decisions.md");
    const LEDGER: &str = include_str!("../../../../docs/premises.md");
    const CHECKS: &str = include_str!("mod.rs");
    let entry = |n: &str| REGISTER.iter().find(|e| e.0 == n);
    let mut cases = 0u64;

    // the same decisions here and in the pages
    let here: BTreeSet<&str> = REGISTER.iter().map(|e| e.0).collect();
    if here.len() != REGISTER.len() {
        return Err("a decision is in the register twice".into());
    }
    let list = LIST.split("## The rows by the rule").next().unwrap_or("");
    let listed: BTreeSet<&str> = first_column(list).collect();
    let numbers: BTreeSet<&str> = listed.iter().map(|n| number(n)).collect();
    let marks = ["decision of the author", "ecided* (the author", "onfirmed by the author", "ecided by the author", "**Withdrawn**"];
    let ledger = |what: &'static [&'static str]| LEDGER.lines().filter(move |l| l.starts_with("| ") && !number(l).is_empty() && what.iter().any(|m| l.contains(m)));
    let mut there = listed.clone();
    there.extend(LEDGER.lines().filter(|l| l.starts_with("| ") && marks.iter().any(|m| l.contains(m))).map(number).filter(|n| !n.is_empty() && !numbers.contains(n)));
    if let Some(n) = here.symmetric_difference(&there).next() {
        return Err(format!("#{n} is a decision in the register or in the pages, and not in both"));
    }

    // in use, or given up for something that is in use; and the pages say so too
    let checked: BTreeSet<&str> = CHECKS.lines().filter(|l| l.starts_with("        (\"")).flat_map(|l| l.split('#').skip(1).map(number)).collect();
    let rows = decided();
    let coded: BTreeSet<&str> = rows.iter().map(|d| number(d.of)).collect();
    let (mut both, mut row_only, mut check_only, mut neither) = (0, 0, 0, vec![]);
    let mut gone = vec![];
    let mut weights: BTreeMap<Weight, u32> = Default::default();
    let mut serves: BTreeMap<Priority, u32> = Default::default();
    for (n, used, weight, for_what, says) in REGISTER.iter() {
        match used {
            InUse => {
                match (coded.contains(number(n)), checked.contains(number(n))) {
                    (true, true) => both += 1,
                    (true, false) => row_only += 1,
                    (false, true) => check_only += 1,
                    (false, false) => neither.push(format!("#{n}")),
                }
                *weights.entry(*weight).or_default() += 1;
                if *weight == Shapes {
                    for_what.iter().for_each(|p| *serves.entry(*p).or_default() += 1);
                }
            }
            Replaced(by) => {
                if !REGISTER.iter().any(|e| number(e.0) == *by && e.1 == InUse) && !checked.contains(by) {
                    fail("replaced by what isn't in use", (n, by))?;
                }
                gone.push(format!("| #{n} | {says} | #{by} |"));
            }
            Withdrawn => {
                if !ledger(&["**Withdrawn**"]).any(|l| number(l) == *n) {
                    fail("the ledger doesn't say that it is withdrawn", n)?;
                }
                gone.push(format!("| #{n} | {says} | withdrawn |"));
            }
        }
        if (*weight == Shapes) == for_what.is_empty() && *weight != Telling {
            fail("whatever shapes the model serves a priority, and a convention none", n)?;
        }
    }

    // each fact pulls one way, in every decision; and what the register says a decision serves is what its row turns on
    let of = |f: F| OF_FACTS.iter().find(|e| e.0 == f).and_then(|e| e.1);
    let mut odd: Vec<(&str, F)> = vec![];
    let mut elsewhere: Vec<String> = vec![];
    let mut by_none: Vec<&str> = vec![];
    // rivals that turn a fact round or bring in one that belongs to no priority; that leave out all that some priority says there; or do neither
    let mut rivals = [0u32; 3];
    let mut ours_turn: BTreeMap<Priority, u32> = Default::default();
    // of two priorities that pull apart in a decision, the first against it and the second for it: it always goes against it, never, or it turns on more
    let mut apart: BTreeMap<(Priority, Priority), [Vec<&str>; 3]> = Default::default();
    for d in &rows {
        let ws = worlds(d.facts);
        let n = number(d.of);
        let e = entry(d.of.trim_start_matches('#')).or_else(|| REGISTER.iter().find(|e| number(e.0) == n));
        let in_use = REGISTER.iter().any(|e| number(e.0) == n && e.1 == InUse);
        let turn = |rule| -> Vec<(F, bool)> { d.facts.iter().enumerate().filter_map(|(i, &f)| { let (a, b) = turning(rule, &ws, i); (a + b > 0).then_some((f, a > 0)) }).collect() };
        let ours = turn(d.ours);
        cases += ws.len() as u64;
        if in_use {
            odd.extend(ours.iter().filter(|(f, against)| of(*f).is_none_or(|p| p.1 != *against)).map(|(f, _)| (d.of, *f)));
        }
        let served: BTreeSet<Priority> = ours.iter().filter_map(|(f, _)| of(*f).map(|p| p.0)).collect();
        served.iter().for_each(|p| *ours_turn.entry(*p).or_default() += 1);
        let mut parts = served.clone();
        for (_, rival) in &d.rivals {
            cases += ws.len() as u64;
            let its = turn(*rival);
            let its_p: BTreeSet<Priority> = its.iter().filter_map(|(f, _)| of(*f).map(|p| p.0)).collect();
            parts.extend(&its_p);
            let round = its.iter().any(|(f, against)| of(*f).is_none_or(|p| p.1 != *against) && !ours.contains(&(*f, *against)));
            rivals[if round { 0 } else if served.iter().any(|p| !its_p.contains(p)) { 1 } else { 2 }] += 1;
        }
        if let Some(e) = e {
            if e.2 == Shapes && !e.3.iter().any(|p| parts.contains(p)) {
                // that something counts the same for everybody is no fact of one case, so no row can show it; and a word that means something else in a row doesn't show what it turns on
                if e.3.contains(&Same) { by_none.push(d.of) } else if !OTHER_WAY.iter().any(|o| o.0 == d.of) { elsewhere.push(format!("{} {:?} {:?}", d.of, e.3, parts)) }
            }
        }
        if in_use {
            for (f, _) in ours.iter().filter(|x| x.1) {
                for (g, _) in ours.iter().filter(|x| !x.1) {
                    let (Some(p), Some(q)) = (of(*f), of(*g)) else { continue };
                    let on = |k: u32, f: F| d.facts.iter().position(|&h| h == f).is_some_and(|i| k >> i & 1 == 1);
                    let both: BTreeSet<bool> = ws.iter().filter(|(k, _)| on(*k, *f) && on(*k, *g)).map(|(_, w)| (d.ours)(w)).collect();
                    let at = match (both.contains(&true), both.contains(&false)) { (true, false) => 0, (false, true) => 1, (true, true) => 2, _ => continue };
                    let list = &mut apart.entry((p.0, q.0)).or_default()[at];
                    if !list.contains(&d.of) { list.push(d.of) }
                }
            }
        }
    }
    let known: Vec<(&str, F)> = OTHER_WAY.iter().map(|o| (o.0, o.1)).collect();
    if odd != known {
        return Err(format!("facts that tell the other way: {odd:?}"));
    }
    if !elsewhere.is_empty() {
        return Err(format!("decisions that turn on nothing that the register says they serve: {elsewhere:#?}"));
    }

    let mut page = vec!["== use".to_string()];
    let used = REGISTER.iter().filter(|e| e.1 == InUse).count();
    page.push(format!("{} decisions: {used} in use, {} not", REGISTER.len(), gone.len()));
    page.push(format!("{both} have a row of their own beside their rivals and a check, {row_only} a row, {check_only} a check, and {} neither", neither.len()));
    page.push(if neither.is_empty() { "–".into() } else { neither.join(", ") });
    page.push("== gone".into());
    page.extend(gone);
    page.push("== weights".into());
    let weight = |w| weights.get(&w).copied().unwrap_or(0);
    page.push(format!("{} shape the model, {} are conventions, and {} say how something is told", weight(Shapes), weight(Convention), weight(Telling)));
    page.push("== priorities".into());
    for (p, says, premises) in PRIORITIES {
        page.push(format!("| **{p:?}** | {says} | {premises} | {} | {} |", serves.get(&p).copied().unwrap_or(0), ours_turn.get(&p).copied().unwrap_or(0)));
    }
    page.push("== rivals".into());
    page.push(format!("{} rivals turn a fact round, or bring in one that belongs to no priority; {} leave out all that some priority says there; {} do neither", rivals[0], rivals[1], rivals[2]));
    page.push("== other way".into());
    page.extend(OTHER_WAY.iter().map(|(n, f, why)| format!("| {n} | {} | {why} |", decided::say(*f))));
    page.push(format!("({})", by_none.join(", ")));
    page.push("== apart".into());
    for ((p, q), l) in &apart {
        let show = |v: &Vec<&str>| if v.is_empty() { "–".into() } else { v.join(", ") };
        page.push(format!("| {p:?} | {q:?} | {} | {} | {} |", show(&l[0]), show(&l[1]), show(&l[2])));
    }
    page.push("== register".into());
    for (n, used, weight, for_what, says) in REGISTER.iter().filter(|e| e.1 == InUse) {
        let _ = used;
        let what = if *weight == Convention { "a convention".to_string() } else {
            let list: Vec<String> = for_what.iter().map(|p| format!("{p:?}")).collect();
            format!("{}{}", if *weight == Telling { "told: " } else { "" }, list.join(", "))
        };
        page.push(format!("| #{n} | {says} | {what} |"));
    }
    Ok(Read { page, cases })
}

/// `ae justify decisions`: the register, as docs/register.md has it.
pub fn decisions() -> String {
    match read() {
        Ok(r) => r.page.join("\n") + "\n",
        Err(e) => format!("FAILS: {e}\n"),
    }
}

/// The register beside the pages and the rows in `decided.rs` (#515).
pub(super) fn register() -> Check {
    read().map(|r| r.cases)
}

/// Under which priority each sentence of the small model stands (docs/core.md, in its order). Five says two things: that a wrong takes no claim from others is Own as much.
const UNDER: [Priority; 11] = [Heard, Same, Own, Same, Acts, Own, Told, Acts, Heard, Least, Acts];

/// The premises under the six priorities (#516). *First,* whether each priority is needed: in how many cases of the two tables no other speaks. *Then* how much of "the least that is enough" follows: a force is made of what it takes from the attacker, and `stops` says which are enough. If each part of a force has to be permitted, in whatever order it comes, and whoever has been stopped has its own like everybody else, then a force is permitted only if no part of it is enough. Beside that the sentence itself, which counts.
pub(super) fn under_priorities() -> Check {
    let mut cases = 0u64;
    let mut alone: BTreeMap<Priority, [u32; 2]> = Default::default();
    let mut hear = |says: Vec<(u32, bool)>, table: usize| {
        cases += 1;
        let who: BTreeSet<Priority> = says.iter().map(|s| UNDER[s.0 as usize - 1]).collect();
        if let (1, Some(p)) = (who.len(), who.first()) {
            alone.entry(*p).or_default()[table] += 1;
        }
    };
    every_thing().iter().for_each(|t| hear(on_thing(t, NOW), 0));
    conduct_without_drones().iter().for_each(|f| hear(on_conduct(f, NOW), 1));

    // which sets of four things that a force may take would stop the act: whatever holds an enough one is enough
    let (mut kinds, mut same, mut more) = (0u32, 0u32, 0u32);
    // forces that hold more than is enough: let pass by "whatever stops it", by the count, and by the order
    let mut excess = [0u32; 3];
    for stops in 0u32..1 << 16 {
        let on = |force: u32| stops >> force & 1 == 1;
        if (0..16u32).any(|a| on(a) && (0..4).any(|i| !on(a | 1 << i))) || stops == 0 || on(0) {
            continue;
        }
        kinds += 1;
        cases += 16;
        let least = (0..16u32).filter(|&a| on(a)).map(u32::count_ones).min().unwrap_or(0);
        // taking them one after another, in any order: none once it is stopped
        fn passes(force: u32, took: u32, on: &dyn Fn(u32) -> bool) -> bool {
            took == force || (!on(took) && bits(force & !took, 4).all(|i| passes(force, took | 1 << i, on)))
        }
        let by_order: Vec<u32> = (0..16).filter(|&a| on(a) && passes(a, 0, &on)).collect();
        let by_count: Vec<u32> = (0..16).filter(|&a| on(a) && a.count_ones() == least).collect();
        if let Some(a) = by_count.iter().find(|a| !by_order.contains(a)) {
            return fail("the least force, and a part of it is forbidden", (stops, a));
        }
        if by_order == by_count { same += 1 } else { more += 1 }
        for a in (0..16u32).filter(|&a| on(a) && bits(a, 4).any(|i| on(a & !(1 << i)))) {
            excess[0] += 1;
            excess[1] += u32::from(by_count.contains(&a));
            excess[2] += u32::from(by_order.contains(&a));
        }
    }
    counts(format!("{alone:?}; {kinds} {same} {more}; {excess:?}"), "{Heard: [110, 239], Own: [320, 194], Acts: [72, 357], Told: [32, 86], Least: [0, 477], Same: [8, 23]}; 166 94 72; [875, 0, 0]")?;
    Ok(cases)
}

/// Mirror images (#519). Two robots, one place, and whoever hasn't it dies. Each of five things may point to the one, to the other, to neither or to both: who chose the step that left too little, who wronged the other, whose the place is, who is in it; and whether its owner let the other in. Heard speaks for both, so it settles nothing. The questions of #498, #462, #455 and first use are asked in their order.
/// Counted: the cases, those that each question settles, those that none does, and of these the ones that are their own mirror image: with the names exchanged they are what they were.
/// *Last,* of the decisions in which Heard, Own and Acts pull apart and more is asked: to which priority does the fact belong that settles it?
pub(super) fn mirror_images() -> Check {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum At { One, Other, Neither, Both }
    const EACH: [At; 4] = [At::One, At::Other, At::Neither, At::Both];
    // whoever is pointed at alone: true is the one
    let alone = |a: At| match a { At::One => Some(true), At::Other => Some(false), At::Neither | At::Both => None };
    let swap = |a: At| match a { At::One => At::Other, At::Other => At::One, both => both };
    let (mut cases, mut settled, mut mirrored) = (0u64, [0u32; 6], 0u32);
    for (step, wrong, owner, inside) in EACH.into_iter().flat_map(|s| EACH.into_iter().flat_map(move |w| EACH.into_iter().flat_map(move |o| EACH.map(|i| (s, w, o, i))))) {
        for let_in in [false, true] {
            // to let somebody in there has to be an owner, and another that is inside
            if let_in && (alone(owner).is_none() || !(inside == swap(owner) || inside == At::Both)) {
                continue;
            }
            cases += 1;
            // who stays?
            let says = [alone(step).map(|w| !w), alone(wrong).map(|w| !w), if let_in { alone(owner).map(|w| !w) } else { None }, alone(owner), alone(inside)];
            let by = says.iter().position(Option::is_some).unwrap_or(5);
            settled[by] += 1;
            mirrored += u32::from(by == 5 && [step, wrong, owner, inside].iter().all(|&a| swap(a) == a));
        }
    }
    // two facts that pull apart, one against it and one for it, each of another of the three; what settles it where both hold?
    let of = |f: F| OF_FACTS.iter().find(|e| e.0 == f).and_then(|e| e.1);
    let three = |f: F| of(f).map(|p| p.0).filter(|p| matches!(p, Heard | Own | Acts));
    let mut by: BTreeMap<Priority, BTreeSet<&str>> = Default::default();
    let mut asked: BTreeSet<&str> = Default::default();
    for d in decided().iter().filter(|d| REGISTER.iter().any(|e| number(e.0) == number(d.of) && e.1 == InUse)) {
        let ws = worlds(d.facts);
        let n = d.facts.len();
        for (i, j) in (0..n).flat_map(|i| (0..n).map(move |j| (i, j))) {
            let (Some(p), Some(q)) = (three(d.facts[i]), three(d.facts[j])) else { continue };
            let (against, helps) = (turning(d.ours, &ws, i).0 > 0, turning(d.ours, &ws, j).1 > 0);
            if p == q || !against || !helps {
                continue;
            }
            for k in (0..n).filter(|&k| k != i && k != j) {
                cases += 1;
                let both = |k: u32| k >> i & 1 == 1 && k >> j & 1 == 1;
                let verdict = |code: u32| ws.iter().find(|w| w.0 == code).map(|w| (d.ours)(&w.1));
                if ws.iter().any(|w| both(w.0) && w.0 >> k & 1 == 0 && verdict(w.0 | 1 << k).is_some_and(|v| v != (d.ours)(&w.1))) {
                    asked.insert(d.of);
                    if let Some(r) = of(d.facts[k]) { by.entry(r.0).or_default().insert(d.of); }
                }
            }
        }
    }
    let by: Vec<String> = by.iter().map(|(p, l)| format!("{p:?} {}", l.len())).collect();
    counts(format!("{cases} {settled:?} {mirrored} {} {by:?}", asked.len()), "429 [160, 80, 16, 32, 16, 16] 16 19 [\"Heard 16\", \"Own 5\", \"Acts 9\", \"Told 1\", \"Least 1\"]")?;
    Ok(cases)
}
