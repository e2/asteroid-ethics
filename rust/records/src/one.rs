//! Decisions that are one rule, decided again for another case or against another exception (#551). To change one of them is to change the rule, and so all of them. That they have the same rule in code is checked in ../../justify/src/second/decided.rs; that they mean the same is judged by reading.

/// A rule, and the decisions that are cases of it. The first is the one in which the rule itself is argued.
#[derive(Clone, Copy, Debug)]
pub struct One {
    pub says: &'static str,
    pub of: &'static [&'static str],
}

#[rustfmt::skip]
pub const ONE: &[One] = &[
    One { says: "What one rightly began is one's own until one lets it go, by one's own word or hand. (What one owes, or brought on, is asked elsewhere.) The others each try an exception: a use that seems over, silence, want, another place, a way that seems unused, want of one's own making, a small loss, others that need it more.", of: &["#392", "#195", "#222", "#237", "#263", "#340", "#453", "#470", "#492", "#438", "#346 (6)"] },
    One { says: "For another's life one gives up what is one's own if one's own act left the other without, and not otherwise: nobody has to provide.", of: &["#154", "#402", "#378", "#456"] },
    One { says: "For good a guardian loses its drone only if it saw what came of its neglect and goes on. Whoever was told that it never looks has seen it.", of: &["#432", "#443"] },
    One { says: "What has an owner others use by its leave, and not otherwise, whether or not it is in use.", of: &["#387", "#436", "#442", "#466", "#469", "#474"] },
    One { says: "What one grows or builds on one's own gives way where it stops a use of another's that was first, unless something milder does.", of: &["#512", "#513"] },
    One { says: "One owes for what one's own act had a part in: all of it, once, however many had one, and nothing of what one had none in.", of: &["#447", "#514", "#414", "#422"] },
    One { says: "For what another does with it one answers if one saw it coming and helped it on.", of: &["#370 (3)", "#180", "#423"] },
    One { says: "One owes for what one's act brings that one could have told of, also if one didn't look, and also if one was robbed in between of what would have done it anyway.", of: &["#290", "#420", "#430"] },
    One { says: "What is owed for a loss goes on till the loss would surely have come anyway.", of: &["#399", "#405 (2)"] },
    One { says: "What one's act does to another counts only if it stops a use that the other had.", of: &["#300", "#426"] },
    One { says: "A warning frees of what the other could tell from it, and of no more.", of: &["#429", "#424"] },
    One { says: "A wrong falls on its doer, with all that it surely cost, announced or not, and on nobody else.", of: &["#295", "#439", "#499 (2)"] },
    One { says: "Whoever could tell of something and hands it on in silence answers for it until somebody takes it on rightly and knows, and could stand for it as far as others could tell.", of: &["#421", "#428"] },
    One { says: "Nobody owes for what it couldn't avert.", of: &["#308", "#434"] },
    One { says: "Whoever has surely struck may be held until it is shown that it needn't be.", of: &["#149", "#346 (3)"] },
    One { says: "Only one that is itself about to end a life or a voice may be killed, whether or not it means it, and only if nothing less stops it. (A bystander that would surely die anyway is #174.)", of: &["#162", "#163", "#480"] },
    One { says: "Whoever attacked stays held as long as nothing milder does and others can't tell that it is over.", of: &["#203", "#198"] },
    One { says: "What somebody said, allowed or knew counts as far as others could tell it.", of: &["#365", "#358 (5)", "#412"] },
    One { says: "A guardian may choose for its drone whatever nothing else surely beats.", of: &["#187", "#437"] },
];

/// Decisions whose rule reads like that of others, and that are no case of it, with the reason.
pub const ALIKE: &[(&str, &str)] = &[
    ("#467", "that one has the home in hand counts there as having begun; in #349 what is in hand is what was given already"),
    ("#371 (3)", "it says in whose place a creditor may ask; #408 says when what was lent goes back"),
    ("#493", "of a thing it rests on having begun; of a body (#284) it follows from being heard"),
    ("#476", "what was shown there is an offer, which binds as long as it stands; in #433 it is whether a thing passed"),
    ("#223", "what has to be sure there is whose it is; in #475, whether its owner can still have it"),
    ("#372", "it is about who has to show something; #173 is about whom one left helpless"),
    ("#133", "the loss is its own there, and so it bears what it could have averted"),
    ("#252", "it says what rivals over a norm are to be told; #217 says that one isn't bound by refusing"),
    ("#441", "what has to be sure there is that somebody can't argue; in #187, that a choice does harm"),
];

/// The rule that a decision is a case of.
pub fn rule_of(of: &str) -> Option<&'static One> {
    ONE.iter().find(|o| o.of.contains(&of))
}

/// The premises that all the results of a rule name.
pub fn in_common(o: &One) -> Vec<crate::Id> {
    let results: Vec<_> = o.of.iter().filter_map(|d| crate::result(d.trim_start_matches('#').split(' ').next()?.parse().ok()?)).collect();
    results.first().map_or(vec![], |r| r.rests.iter().copied().filter(|p| results.iter().all(|r| r.rests.contains(p))).collect())
}
