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
    ("31", Own("a word that somebody takes up freely is only a word, whatever it hides")),
    ("131", By(&[128, 130])),
    ("133", Own("what a victim lets grow is still the wrongdoer's alone")),
    ("135", Own("a hold ends by what others can tell, and no victim has a say in it")),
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
    ("163", Own("whoever is in danger may save itself, also from one that did no wrong")),
    ("166", By(&[156, 162])),
    ("167", By(&[590])),
    ("168", Own("how alike two cases have to be is for each to say")),
    ("169", By(&[156])),
    ("170", By(&[155, 156])),
    ("171", By(&[156])),
    ("173", By(&[156])),
    ("174", By(&[156, 167])),
    ("176", Own("a threat is a word, and an attack begins with the act")),
    ("177", By(&[167, 174])),
    ("178", Own("pain is owed for at what it was worth, or not at all")),
    ("179", By(&[124, 156])),
    ("180", By(&[124, 179])),
    ("181", Own("nobody is touched without its word, asleep or not")),
    ("182", Own("where nobody did a wrong, the doubt lies where it fell")),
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
    ("196", Own("to have been able to be heard, before one attacked, is enough")),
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
    ("242", Own("whoever is kept from what it needs isn't left able, whether it was using it or not")),
    ("244", Own("a doubt about the norm protects as a doubt about a fact does")),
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
    ("284", Own("whoever lets another into its body, or makes it there, has given it the use of it until it can live elsewhere")),
    ("285", By(&[284])),
    ("286", By(&[])),
    ("289", By(&[155])),
    ("290", By(&[583])),
    ("292", Own("what I speak with is my body, whoever lent it")),
    ("295", By(&[])),
    ("297", By(&[591])),
    ("300", By(&[])),
    ("301", By(&[297])),
    ("304", Own("what was never there can't have been wronged")),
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
    ("397", Own("nothing is owed for what nobody is left to lack")),
    ("399", By(&[115, 152, 397])),
    ("402", By(&[154])),
    ("405 (2)", Own("only what is certain is owed: if its victim may have died anyway, the care ends")),
    ("405 (4)", Own("whoever takes up a claim has all of it, and not each round as it collects it")),
    ("406 (4)", By(&[])),
    ("407", By(&[208, 292, 358, 371])),
    ("408", Own("a voice stays with whoever can't wait for another, also when the loan is over")),
    ("409", By(&[407])),
    ("410", By(&[407])),
    ("411", Own("whoever was careless had a part in it, and goes")),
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
    ("485", Own("one may have found something without being able to tell if it were otherwise")),
    ("486", By(&[])),
    ("488", By(&[156])),
    ("489", By(&[365])),
    ("490", By(&[])),
    ("492", By(&[])),
    ("493", Own("rules need consent as acts do; or neither does")),
    ("494", By(&[203])),
    ("495", By(&[])),
    ("496", By(&[])),
    ("498", Own("what was done first weighs as much as the last step; or whoever did wrong goes")),
    ("499", By(&[498])),
    ("500", By(&[498])),
    ("501", Own("whoever goes on feeling or remembering is the same, whatever else was handed on")),
    ("502", By(&[498, 500])),
    ("507", Own("whoever did a wrong may be made to act, so as to undo it")),
    ("508", By(&[])),
    ("509", Own("whoever does it again has shown that it doesn't hold back, and loses its standing")),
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
    ("535", Own("whoever wakes remembering all of it is the same one, and has moved")),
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
    ("115", "what was likely lost is owed for, as far as it was likely"),
    ("152", "a bar holds for the next that has the thing, and no further"),
];

/// Results that had a choice in them, or that nobody had called decisions, and what it was traced to since.
pub const TRACED: &[(u32, &[u32])] = &[(156, &[582])];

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
    bad.extend(HIDDEN.iter().filter(|h| !ALL.iter().any(|g| bottom(g.0).choices.contains(h.0))).map(|h| format!("grounds.rs: nothing hangs on #{}", h.0)));
    bad
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_chain_leads_to_the_choice_and_the_premises_at_its_end() {
        let b = bottom("539");
        assert_eq!((b.choices, b.premises), (BTreeSet::from(["485"]), BTreeSet::new()), "whoever wants to find out: #485, and nothing that can be refused");
        assert!(bottom("502").choices.contains("498"), "over #500 as well");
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
    fn chains_are_followed() {
        assert!(leads_to(502, 498) && !leads_to(498, 502));
    }
}
