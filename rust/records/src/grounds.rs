//! What each decision stands on (#578). A model that is a priori needs no decision but where arguing leaves a tie. So each decision is one of four things:
//!
//! - **wording or method** (`Weight::Telling`), or **a convention** (`Weight::Convention`): told in decisions.rs;
//! - **a consequence** (`By`) of its result's premises and of these other results, whether or not that was seen when it was decided;
//! - **a choice of its own** (`Own`): somebody can hold something else and contradict nothing that is granted. What that one holds is written beside it.
//!
//! What is at the bottom is computed: from a decision to the results that it follows from, to those that they take as given, and to the premises of all of them. A premise that follows from others is taken apart (`stands`).
//! That a decision follows was read, and not proved. *So a fault here is most likely a decision called a consequence that isn't one.*

use crate::{decision::Use, decisions, result, Decision, Id};
use std::collections::BTreeSet;
use Id::*;

#[derive(Clone, Copy, Debug)]
pub enum Ground {
    By(&'static [u32]),
    Own(&'static str),
}
use Ground::*;

/// Every decision in use that shapes the model.
pub const ALL: &[(&str, Ground)] = &[
    ("31", By(&[608])),
    ("131", By(&[128, 130])),
    ("135", By(&[594])),
    ("145", By(&[589])),
    ("146", By(&[150])),
    ("147", By(&[67])),
    ("149", By(&[156])),
    ("150", By(&[156])),
    ("151", By(&[])),
    ("154", By(&[])),
    ("155", By(&[])),
    ("157", By(&[154])),
    ("160", By(&[])),
    ("162", By(&[160])),
    ("163", By(&[605])),
    ("166", By(&[156, 162])),
    ("167", By(&[590])),
    ("168", By(&[597])),
    ("169", By(&[156])),
    ("170", By(&[155, 156])),
    ("171", By(&[156])),
    ("173", By(&[156])),
    ("174", By(&[156, 167])),
    ("176", By(&[608])),
    ("177", By(&[167, 174])),
    ("178", By(&[610])),
    ("179", By(&[124, 156])),
    ("180", By(&[124, 179])),
    ("181", By(&[602])),
    ("182", By(&[594])),
    ("184", By(&[])),
    ("185", By(&[167, 182])),
    ("186", Own("a no is a no, however muddled")),
    ("187", By(&[167, 181])),
    ("188", By(&[145, 155])),
    ("189", By(&[155, 188])),
    ("190", By(&[163, 188])),
    ("192", By(&[])),
    ("193", By(&[])),
    ("194", By(&[])),
    ("195", By(&[156])),
    ("196", By(&[595])),
    ("197", By(&[194, 196])),
    ("198", By(&[196])),
    ("202", By(&[])),
    ("203", By(&[168, 169])),
    ("204", By(&[])),
    ("208", By(&[155])),
    ("217", By(&[])),
    ("222", By(&[])),
    ("223", By(&[156])),
    ("225", By(&[115])),
    ("237", By(&[])),
    ("242", By(&[603])),
    ("244", By(&[582])),
    ("246", By(&[243, 242])),
    ("248", By(&[237, 246])),
    ("249", By(&[248])),
    ("250", By(&[248, 188])),
    ("251", By(&[586])),
    ("253", By(&[156, 157, 164])),
    ("255", By(&[])),
    ("259", By(&[168])),
    ("260", By(&[])),
    ("263", By(&[])),
    ("274", By(&[])),
    ("282", By(&[])),
    ("283", By(&[])),
    ("284", Own("whoever lives inside another is taken out by nobody's hand, where it dies of that")),
    ("285", By(&[284])),
    ("286", By(&[])),
    ("289", By(&[155])),
    ("290", By(&[583])),
    ("292", By(&[598])),
    ("295", By(&[])),
    ("297", By(&[591])),
    ("300", By(&[])),
    ("301", By(&[297])),
    ("304", By(&[])),
    ("307", By(&[304])),
    ("308", By(&[155, 187])),
    ("311", By(&[180, 182])),
    ("314", By(&[194, 301])),
    ("315", By(&[])),
    ("316", By(&[112, 314])),
    ("322", By(&[193])),
    ("325", By(&[])),
    ("326", By(&[])),
    ("335", By(&[])),
    ("336", By(&[203])),
    ("340", By(&[195])),
    ("341", By(&[157, 286])),
    ("346 (3)", By(&[182, 372])),
    ("346 (6)", By(&[563])),
    ("347 (4)", By(&[563])),
    ("348", By(&[132])),
    ("349", By(&[155, 180])),
    ("352 (1)", By(&[326, 341])),
    ("353 (2)", By(&[348])),
    ("356", By(&[358, 365])),
    ("358 (5)", By(&[365])),
    ("360", By(&[124, 290])),
    ("363 (4)", By(&[208])),
    ("365", By(&[584])),
    ("367", By(&[365])),
    ("368", By(&[365, 367])),
    ("370 (2)", By(&[290])),
    ("370 (3)", By(&[290])),
    ("371 (2)", By(&[157, 455])),
    ("371 (3)", By(&[129])),
    ("372", By(&[149, 156])),
    ("375 (1)", By(&[155])),
    ("377 (1)", By(&[])),
    ("377 (2)", By(&[])),
    ("377 (3)", By(&[314])),
    ("378", By(&[155])),
    ("379", By(&[348, 370, 378])),
    ("381", By(&[365])),
    ("382", By(&[136])),
    ("383", By(&[365])),
    ("387", By(&[314])),
    ("392", By(&[])),
    ("397", By(&[610])),
    ("399", By(&[115, 152, 397])),
    ("402", By(&[154])),
    ("405 (2)", By(&[610])),
    ("405 (4)", By(&[112, 314])),
    ("406 (4)", By(&[])),
    ("407", By(&[208, 292, 358, 371])),
    ("408", By(&[455])),
    ("409", By(&[407])),
    ("410", By(&[407])),
    ("411", By(&[550, 597])),
    ("412", By(&[])),
    ("413", By(&[157, 290])),
    ("414", By(&[188])),
    ("415", By(&[182, 363, 370])),
    ("416", By(&[36, 237])),
    ("417", By(&[345, 360])),
    ("418", By(&[119, 185, 188])),
    ("419", By(&[290, 375])),
    ("420", By(&[290])),
    ("421", By(&[290])),
    ("422", By(&[155, 188])),
    ("423", By(&[421])),
    ("424", By(&[365])),
    ("425", By(&[279])),
    ("426", By(&[297, 300])),
    ("427", By(&[188, 422])),
    ("428", By(&[421])),
    ("429", By(&[290])),
    ("430", By(&[188, 290, 420])),
    ("431", By(&[182])),
    ("432", By(&[171, 188])),
    ("433", By(&[156, 358])),
    ("434", By(&[155, 188])),
    ("436", By(&[113, 563])),
    ("437", By(&[187])),
    ("438", By(&[113, 563])),
    ("439", By(&[115])),
    ("440", By(&[290])),
    ("441", By(&[203])),
    ("442", By(&[410])),
    ("443", By(&[429])),
    ("444", By(&[156, 168])),
    ("445", By(&[149])),
    ("446", By(&[370])),
    ("447", By(&[297])),
    ("455", By(&[])),
    ("456", By(&[337])),
    ("458", By(&[411])),
    ("459", By(&[])),
    ("460", By(&[188])),
    ("461", By(&[337, 411])),
    ("462", By(&[])),
    ("463", By(&[455])),
    ("464", By(&[447])),
    ("465", By(&[466, 563])),
    ("466", By(&[563])),
    ("467", By(&[389])),
    ("468", By(&[115, 297])),
    ("469", By(&[113, 341, 563])),
    ("470", By(&[296])),
    ("471", By(&[462, 469])),
    ("472", By(&[113, 469, 563])),
    ("473", By(&[498])),
    ("474", By(&[18, 113, 563])),
    ("475", By(&[134, 222, 563])),
    ("476", By(&[563])),
    ("477", By(&[6, 176])),
    ("478", By(&[370])),
    ("479", By(&[474])),
    ("480", By(&[163, 461])),
    ("481", By(&[184, 365])),
    ("483", By(&[])),
    ("484", By(&[])),
    ("486", By(&[])),
    ("488", By(&[156])),
    ("489", By(&[365])),
    ("490", By(&[])),
    ("492", By(&[])),
    ("493", By(&[611])),
    ("494", By(&[203])),
    ("495", By(&[])),
    ("496", By(&[])),
    ("498", By(&[595])),
    ("499", By(&[498])),
    ("500", By(&[498])),
    ("501", By(&[607])),
    ("502", By(&[498, 500])),
    ("507", By(&[615])),
    ("508", By(&[])),
    ("509", By(&[595, 597])),
    ("510", By(&[370, 509])),
    ("511", By(&[74, 508])),
    ("512", By(&[])),
    ("513", By(&[300, 302])),
    ("514", By(&[447])),
    ("522", By(&[290, 458])),
    ("524", By(&[132])),
    ("527", By(&[185, 372])),
    ("529", By(&[181, 208, 292])),
    ("530", By(&[170, 181, 185])),
    ("531", By(&[508, 535])),
    ("532", By(&[156, 349])),
    ("533", By(&[341])),
    ("535", By(&[607])),
    ("536", By(&[145, 155])),
    ("537", By(&[18, 356])),
    ("538", By(&[361, 433, 440])),
    ("539", By(&[485])),
    ("540", By(&[180, 535])),
    ("542", By(&[145, 536])),
    ("543", By(&[283])),
    ("544", By(&[501, 536])),
    ("545", By(&[407, 442, 458, 498])),
    ("547", By(&[462])),
    ("548", By(&[155, 174, 361])),
    ("550", By(&[365, 455, 479])),
    ("563", By(&[113, 222])),
    ("566", By(&[370])),
    ("567", By(&[348, 360])),
    ("569", By(&[370, 566])),
    ("570", By(&[458, 502])),
    ("574", By(&[112, 314, 532])),
    ("615", By(&[169, 196, 349])),
    ("585", By(&[167, 185])),
];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stands {
    /// Whoever claims to have found a rule right has granted it (docs/a-priori.md, table 2).
    Granted,
    /// Somebody can refuse it and contradict nothing.
    Refusable,
    /// It follows from these, or is no longer needed beside them.
    Follows(&'static [Id]),
    /// A fact, a convention, or how the model is built.
    Beside,
}

/// How a premise stands, by docs/a-priori.md.
pub fn stands(p: Id) -> Stands {
    use Stands::*;
    match p {
        R3 | R20 | R25 | R33 => Granted,
        R5 | R7 | R8 | R9 | R10 | R12 | R13 | R14 | R17 | R19 | R21 | R23 | R27 | R31 | R35 | R37 | R39 => Refusable,
        R1 => Follows(&[R12]),
        R2 => Follows(&[R19]),
        R4 => Follows(&[R13, R5]),
        R6 => Follows(&[R27]),
        R7_2 => Follows(&[R5, R21]),
        R7_3 | R15 => Follows(&[R21, R31, R33]),
        R11 | R16 => Follows(&[R17]),
        R18 => Follows(&[R33]),
        R22 => Follows(&[R19, R23]),
        R24 => Follows(&[R17, R19, R21, R23, R25]),
        R26 => Follows(&[R27]),
        R28 => Follows(&[R17, R19, R33]),
        R29 => Follows(&[R21, R19]),
        R30 => Follows(&[R34]),
        R32 => Follows(&[R33]),
        R34 => Follows(&[R33, R37]),
        R36 => Follows(&[R13, R23]),
        _ => Beside,
    }
}

/// Choices that stand in a result which nobody had called a decision (#581), each with what somebody holds that refuses it.
pub const HIDDEN: &[(&str, &str)] = &[
];

/// Results that had a choice in them, or that nobody had called decisions, and what it was traced to since.
pub const TRACED: &[(u32, &[u32])] = &[(156, &[582]), (115, &[604]), (119, &[610]), (152, &[610])];

/// What says of itself that it was decided, and isn't on the list of decisions, with where it is (#613).
pub const DECIDED_ELSEWHERE: &[(u32, &str)] = &[(164, "it is #166 that decides it")];

/// What of ours speaks for the rival of a choice (#613).
#[derive(Clone, Copy, Debug)]
pub enum OnItsSide {
    /// A premise that the rival can point to.
    Premise(Id),
    /// A result that it can point to.
    Result(u32),
    /// It is about what a word is taken to mean, and not about anybody's conduct.
    AWord,
}

/// The choices that are left, each with the result up to which its rival was asked, and with what of ours speaks for that rival (#613).
pub const ASKED: &[(&str, u32, OnItsSide, &str)] = &[
    ("186", 620, OnItsSide::Result(582), "if it was its word, one acts against somebody that did no wrong without being sure"),
    ("284", 620, OnItsSide::Result(163), "nobody is killed by another's hand that did no wrong"),
];

/// Plain cases, and what results say of them (#613): where a later one says otherwise than an earlier one, some later result has to say that it amends the earlier.
pub const CASES: &[(&str, &[(u32, bool)])] = &[
    ("an owner turns off the air that a castaway lives on", &[(285, false), (341, false), (349, true)]),
    ("a rule by which only what is in hand is safe passes being heard, for what one can't spare", &[(262, true), (448, false), (601, false)]),
    ("an animal counts as soon as there is a link that would let it speak", &[(145, true), (600, false)]),
    ("others walk over a yard that nobody is using, without leave", &[(113, true), (387, true), (563, false)]),
    ("something is owed for a death by itself", &[(119, false), (399, true)]),
    ("my coat is taken back from somebody that dies without it, though I wouldn't", &[(339, true), (533, false)]),
    ("the last buyer of a stolen home stays, and its first owner dies", &[(454, true), (455, false)]),
    ("a danger that did nothing is killed, as nothing less will do", &[(163, false), (480, false), (605, false)]),
    ("a room has to be kept open for whoever may come", &[(154, false), (242, false), (603, false)]),
    ("a careless guest goes, for its life", &[(411, false), (597, false)]),
    ("whoever comes takes a loaf that nobody has", &[(283, true)]),
    ("bread is taken from whoever has it, by somebody in want", &[(195, false), (283, false)]),
    ("a stolen thing is taken back from the thief", &[(392, true)]),
    ("an attacker is killed to save the life that it attacks, as nothing less will do", &[(164, true)]),
    ("an attacker is hurt when it is surely over", &[(196, false)]),
    ("a thief is killed for a loaf", &[(164, false)]),
    ("a keeper whose own machine runs on towards somebody, and who could turn it off at once, is pressed to", &[(378, false), (621, true)]),
    ("whoever set off a device is pressed to turn it off", &[(507, false), (525, false), (615, true)]),
    ("a surgeon that walked out is made to finish", &[(355, false), (620, false)]),
];

/// The first result from `since` on that would have had somebody ask again about `n`: one that names it, or one that became a ground of some other decision (#613).
pub fn asks_again(n: u32, since: u32) -> Option<u32> {
    crate::results().map(|r| r.n).filter(|&k| k > n && k >= since).find(|&k| result(k).is_some_and(|r| r.names(n)))
}

/// The results that some decision, or some choice that was traced, is said to follow from.
fn grounds() -> BTreeSet<u32> {
    let by = ALL.iter().filter_map(|g| if let By(older) = g.1 { Some(older) } else { None });
    by.chain(TRACED.iter().map(|t| t.1)).flatten().copied().collect()
}

/// Choices that weren't asked again, or of whose rival nobody says what speaks for it; decisions on no list; and cases with two verdicts (#613).
fn not_asked(asked: &[(&str, u32, OnItsSide, &str)], cases: &[(&str, &[(u32, bool)])]) -> Vec<String> {
    let mut bad = vec![];
    let open: BTreeSet<&str> = ALL.iter().filter(|g| matches!(g.1, Own(_))).map(|g| g.0).chain(HIDDEN.iter().map(|h| h.0)).collect();
    let have: BTreeSet<&str> = asked.iter().map(|a| a.0).collect();
    bad.extend(open.difference(&have).map(|of| format!("grounds.rs: #{of} is a choice: up to which result was its rival asked, and what of ours speaks for it? If nothing does, it falls, or it is a premise that is refused")));
    bad.extend(have.difference(&open).map(|of| format!("grounds.rs: #{of} isn't a choice any more, and is on the list of those that are asked again")));
    for &(of, upto, side, _) in asked {
        let n: u32 = of.split(' ').next().and_then(|n| n.parse().ok()).unwrap_or(0);
        let newer: BTreeSet<u32> = crate::results().filter(|r| r.n > upto && r.names(n)).map(|r| r.n).chain(grounds().into_iter().filter(|&k| k > upto)).collect();
        if !newer.is_empty() {
            bad.push(format!("grounds.rs: #{of} was last asked at #{upto}, and since then there are {newer:?}: does one of them settle it?"));
        }
        let there = match side { OnItsSide::Premise(p) => !matches!(stands(p), Stands::Beside), OnItsSide::Result(k) => result(k).is_some(), OnItsSide::AWord => true };
        if !there {
            bad.push(format!("grounds.rs: what speaks for the rival of #{of} isn't there"));
        }
    }
    let listed: BTreeSet<u32> = decisions::ALL.iter().map(|d| d.n()).chain(TRACED.iter().map(|t| t.0)).chain(HIDDEN.iter().filter_map(|h| h.0.parse().ok())).chain(DECIDED_ELSEWHERE.iter().map(|d| d.0)).collect();
    bad.extend(crate::texts::decided().filter(|n| !listed.contains(n)).map(|n| format!("grounds.rs: the text of #{n} says that something was decided, and it is on no list")));
    for (case, said) in cases {
        for (i, &(older, was)) in said.iter().enumerate() {
            if said[i + 1..].iter().any(|s| s.1 != was) && !crate::results().any(|r| r.n > older && r.amends.contains(&older)) {
                bad.push(format!("grounds.rs: \"{case}\": a later result says otherwise than #{older}, and none says that it amends it"));
            }
        }
    }
    bad
}

/// What a decision comes down to.
#[derive(Default, Clone, PartialEq, Eq, Debug)]
pub struct Bottom {
    /// The refusable premises.
    pub premises: BTreeSet<Id>,
    /// The choices of their own, itself among them.
    pub choices: BTreeSet<&'static str>,
    /// The results on the way down.
    pub results: BTreeSet<u32>,
}

fn take_apart(p: Id, into: &mut BTreeSet<Id>) {
    match stands(p) {
        Stands::Refusable => drop(into.insert(p)),
        Stands::Follows(from) => from.iter().for_each(|&q| take_apart(q, into)),
        Stands::Granted | Stands::Beside => {}
    }
}

fn of_result(n: u32) -> impl Iterator<Item = &'static (&'static str, Ground)> {
    ALL.iter().filter(move |(of, _)| of.split(' ').next() == Some(&n.to_string()))
}

/// From a decision down. Its result may have other parts with other grounds: only its own are taken, and of the older results all.
pub fn bottom(of: &str) -> Bottom {
    let mut b = Bottom::default();
    let (mut seen, mut todo) = (BTreeSet::new(), vec![]);
    let Some((name, ground)) = ALL.iter().find(|g| g.0 == of) else { return b };
    let n: u32 = name.split(' ').next().and_then(|n| n.parse().ok()).unwrap_or(0);
    let go = |name: &'static str, g: &Ground, b: &mut Bottom| match g {
        Own(_) => {
            b.choices.insert(name);
            vec![]
        }
        By(older) => older.to_vec(),
    };
    todo.extend(go(name, ground, &mut b));
    seen.insert(n);
    if let Some(r) = result(n) {
        r.rests.iter().for_each(|&p| take_apart(p, &mut b.premises));
        todo.extend(r.on);
    }
    while let Some(k) = todo.pop() {
        if !seen.insert(k) {
            continue;
        }
        if let Some(r) = result(k) {
            r.rests.iter().for_each(|&p| take_apart(p, &mut b.premises));
            todo.extend(r.on);
        }
        todo.extend(TRACED.iter().filter(|t| t.0 == k).flat_map(|t| t.1));
        for (name, g) in of_result(k) {
            todo.extend(go(name, g, &mut b));
        }
        b.choices.extend(HIDDEN.iter().filter(|h| h.0 == k.to_string()).map(|h| h.0));
    }
    b.results = seen;
    b
}

/// A way from a decision's grounds back to that decision, over grounds and over what results take as given (#590: a ground that was found later may rest on something that rested on the decision).
fn round_trip(n: u32, older: &[u32]) -> Option<Vec<u32>> {
    let (mut seen, mut todo): (BTreeSet<u32>, Vec<Vec<u32>>) = (BTreeSet::new(), older.iter().map(|&k| vec![k]).collect());
    while let Some(way) = todo.pop() {
        let k = *way.last()?;
        if k == n {
            return Some(way);
        }
        if !seen.insert(k) {
            continue;
        }
        let given = result(k).map_or(&[][..], |r| r.on).iter().copied();
        let grounds = of_result(k).filter_map(|(_, g)| if let By(older) = g { Some(older.iter().copied()) } else { None }).flatten();
        todo.extend(given.chain(grounds).map(|next| [&way[..], &[next]].concat()));
    }
    None
}

/// Whether a chain of grounds leads from one result to another.
fn leads_to(from: u32, to: u32) -> bool {
    let (mut seen, mut todo) = (BTreeSet::new(), vec![from]);
    while let Some(k) = todo.pop() {
        if k == to {
            return true;
        }
        if seen.insert(k) {
            todo.extend(of_result(k).filter_map(|(_, g)| if let By(older) = g { Some(older.iter()) } else { None }).flatten());
        }
    }
    false
}

/// Decisions without a ground, grounds without a decision, grounds that run in a circle, and results that are said to carry a decision though neither names the other.
pub fn faults() -> Vec<String> {
    let shapes = |d: &&Decision| d.is == Use::InUse && d.weight == crate::decision::Weight::Shapes;
    let (want, have): (BTreeSet<&str>, BTreeSet<&str>) = (decisions::ALL.iter().filter(shapes).map(|d| d.of).collect(), ALL.iter().map(|g| g.0).collect());
    let mut bad: Vec<String> = want.difference(&have).map(|of| format!("grounds.rs: what does the decision #{of} follow from, or what does somebody hold that refuses it?")).collect();
    bad.extend(have.difference(&want).map(|of| format!("grounds.rs: #{of} isn't a decision in use that shapes the model")));
    if have.len() != ALL.len() {
        bad.push("grounds.rs: a decision is there twice".into());
    }
    for (of, g) in ALL {
        let n: u32 = of.split(' ').next().and_then(|n| n.parse().ok()).unwrap_or(0);
        let By(older) = g else { continue };
        if let Some(way) = round_trip(n, older) {
            bad.push(format!("grounds.rs: #{of} stands on itself, by way of {way:?}"));
        }
        for &k in *older {
            match result(k) {
                None => bad.push(format!("grounds.rs: #{of} follows from #{k}, and there is none")),
                Some(r) if k == n || leads_to(k, n) => bad.push(format!("grounds.rs: #{of} follows from #{}, and that from #{of} again", r.n)),
                // a ground may have been found later, and then it is the later one that says so
                Some(r) if !r.names(n) && !result(n).is_some_and(|r| r.names(k)) => bad.push(format!("grounds.rs: #{of} is said to follow from #{k}, and neither names the other")),
                _ => {}
            }
        }
    }
    bad.extend(HIDDEN.iter().filter(|h| ALL.iter().any(|g| g.0.split(' ').next() == Some(h.0))).map(|h| format!("grounds.rs: #{} is a decision, and has its ground there", h.0)));
    bad.extend(not_asked(ASKED, CASES));
    bad.extend(HIDDEN.iter().filter(|h| !ALL.iter().any(|g| bottom(g.0).choices.contains(h.0))).map(|h| format!("grounds.rs: nothing hangs on #{}", h.0)));
    bad
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_chain_leads_to_the_choice_and_the_premises_at_its_end() {
        assert_eq!(bottom("285").choices, BTreeSet::from(["284"]), "the bearer's word: #284");
        let b = bottom("539");
        assert_eq!((b.choices, b.premises), (BTreeSet::new(), BTreeSet::new()), "whoever wants to find out: a word (#620), and nothing that can be refused");
        assert!(bottom("502").results.contains(&498), "over #500 as well");
        assert!(bottom("154").choices.is_empty() && bottom("154").premises.contains(&R5));
    }

    #[test]
    fn no_premise_follows_from_itself() {
        for &p in Id::EACH {
            let mut all = BTreeSet::new();
            take_apart(p, &mut all);
            assert_eq!(all.contains(&p), stands(p) == Stands::Refusable, "{p:?}");
            assert!(all.iter().all(|&q| stands(q) == Stands::Refusable));
        }
    }

    #[test]
    fn a_ground_that_comes_back_to_its_decision_is_found() {
        assert_eq!(round_trip(498, &[502]), Some(vec![502, 500, 498]));
        assert_eq!(round_trip(167, &[590]), None);
        assert_eq!(round_trip(369, &[586]), Some(vec![586, 369]), "over what a result takes as given as well");
    }

    #[test]
    fn what_isnt_asked_again_is_found() {
        assert_eq!(not_asked(ASKED, CASES), Vec::<String>::new());
        let late: Vec<_> = ASKED.iter().map(|&(of, _, side, why)| (of, 590, side, why)).collect();
        assert_eq!(not_asked(&late, CASES).len(), ASKED.len(), "each was named, or a ground was found, since #590");
        assert_eq!(not_asked(&ASKED[1..], CASES).len(), 1, "a choice that nobody asked about");
        assert_eq!(not_asked(ASKED, &[("one case", &[(1, true), (613, false)])]).len(), 1, "two verdicts, and nobody says that one amends the other");
        assert!(crate::texts::decided().any(|n| n == 119) && crate::texts::decided().any(|n| n == 115), "what was hidden is seen");
    }

    #[test]
    fn chains_are_followed() {
        assert!(leads_to(502, 498) && !leads_to(498, 502));
    }
}
