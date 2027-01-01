//! The criticisms of the model, for docs/criticisms.md: what each says, what it threatens and how it stands. The case for each is made on the page, by hand.

/// A criticism that holds, in whole or in part.
pub struct Criticism {
    pub n: u32,
    pub says: &'static str,
    pub threatens: &'static str,
    /// How much of it is left.
    pub stands: &'static str,
}

/// One that is fully answered, or a point of one (then `n` is the criticism that it belongs to). `shown` names the results that answer it.
pub struct Answered {
    pub n: u32,
    pub says: &'static str,
    pub how: &'static str,
    pub shown: &'static str,
}

pub const HOLD: &[Criticism] = &[
    Criticism {
        n: 1,
        says: "The test already contains first possession",
        threatens: "the claim to *derive* property (#3, #32)",
        stands: "holds for the test, whose own demand settles 24 of 26 kinds of case, and not of the road by being let finish, where no premise settles more than 8 (#388), and 4 of these need only that somebody can finish, the other 4 being the dispute with need (#389); that whoever begins may finish is a premise only for what it can surely spare (#393, #448); a second route avoids it, at the price of R17, R23 and R21 (#66, #79); a third, from objections, needs none of the test, and rests on what counts as an answer and on a pause's not ending a use (#194, #195)",
    },
    Criticism {
        n: 2,
        says: "Whoever holds nothing has nowhere to argue",
        threatens: "universality, or lasting title to all the room",
        stands: "answered for whoever comes with a place or gets one from its maker (#154); holds, as a price the author accepts, for one whose place nobody destroyed or that gave it away: it may use an empty room only by its owner's leave (#469, #563); once inside it isn't put out to die unless somebody else would be lost (#341); and it has no place that is its own. It may die beside open land that it can't get to (#338). The owners together have no more part in that than each alone, and may not fence out whoever has gone about there (#426). That title doesn't bind it, read plainly, comes to every room that has an owner (#465, #469, #563)",
    },
    Criticism {
        n: 3,
        says: "From using to having a right",
        threatens: "everything, self-ownership included",
        stands: "narrowed: for bodies a claim follows from being heard (#193), and for goods from being let finish, which is a premise only for what somebody can surely spare (#393), and has a ground there that names no duty: refusals aren't weighed, and taking comes to rest (#497); on the route by the test it still rests on security (R19), and title is left to 1 and 5 (#63)",
    },
    Criticism {
        n: 4,
        says: "It isn't the speaker's contradiction",
        threatens: "the link to Hoppe, Apel and performative contradiction",
        stands: "narrowed: for impartial rules argued for in every history it is each speaker's own (#161); against privilege the ground is equal standing, or that an objection counts whoever raises it (#192), and the papers now say so",
    },
    Criticism {
        n: 5,
        says: r#""Could have argued" carries the weight"#,
        threatens: "self-ownership outside debate, far goods",
        stands: "met for bodies, by what it is to be heard (#193) and, for a sleeper, R18 or R23; for goods narrowed to one premise, that a permission holds up when contested (R23, #70); for the things one speaks from, finishing there follows from being heard, as long as others can't tell that they aren't needed (#322)",
    },
    Criticism {
        n: 6,
        says: "The test forbids defence until it is amended",
        threatens: "the claim that one principle gives libertarian law",
        stands: "narrowed: that force may be used follows from the premise that gives title its persistence (R21, #160), killing included (#162), and killing over goods is excluded by R18 and R20 (#164); proportion below killing follows once it is said which losses count (#167); holding an attacker afterwards is defence in doubt (#169); an attacker can be heard by stopping, so defence and its end need no exemption on the road from objections (#196), but a hold that nothing the held one does could end takes a further reading there (#198); what a trial has shown stays shown, so holds don't come back for old faults (#336); who bears a doubt follows from premises that weren't made for defence (#482); what is left rests on R21, R28, on which losses count, and on taking whoever surely attacks a life to do it itself (#177)",
    },
    Criticism {
        n: 7,
        says: r#""The only standard" means the only one of this form"#,
        threatens: "every uniqueness claim",
        stands: "now exact: one verdict for each account of when claims begin and end; the premises, not the test, choose the account (#142); need stands only where somebody will die without a thing that surely couldn't have saved its owner (#573, #576), or by acting on what is probable; a last loaf it leaves where it is",
    },
    Criticism {
        n: 8,
        says: "The law runs out where disputes begin",
        threatens: "usefulness as a legal theory",
        stands: "narrowed: ten of the fifteen conventions have an answer now, by premises that ask more than the test does (R25, R31), and the other five have one where nothing was said (#383, #384); the rules stand in joint tables (#248, #352, #368, #371, #378). It holds for what is a matter of fact and price: what a use is worth, what both could tell; and for its hard verdicts. *Most of the answers are adopted by Claude, reviewed December 2026*",
    },
    Criticism {
        n: 9,
        says: "Who is left out",
        threatens: "moral adequacy",
        stands: "holds for those known never to argue, accepted by the author (#145); a rival that protects them by a further mark is consistent, costs R30 alone and leaves title standing, and no condition here chooses its mark (#334); doubt protects whoever may yet (#139); doubt covers whoever looks like someone found to argue (#168), and the first of a new make unless it is shown to be unable (#435); intuitions are now held to one standard, and five count against the model (#165)",
    },
    Criticism {
        n: 10,
        says: "The proofs verify the easy part",
        threatens: r#"the weight "mechanized" seems to carry"#,
        stands: "holds",
    },
    Criticism {
        n: 11,
        says: "One author chose the premises, the rivals and the labels",
        threatens: "trust in all the classifications",
        stands: "holds until reviewed",
    },
];

/// The criticisms of which nothing is left.
pub const ANSWERED: &[Answered] = &[
    Answered { n: 12, says: "Rights that shift with numbers", how: "no title shifts when others come: whoever comes has a place or gets one from its maker. *The price is criticism 2's:* one whose place is gone has no claim to another", shown: "`maker_supplies` (#138), `title_stays` (#154)" },
];

/// Points inside those that hold, which are answered.
pub const POINTS: &[Answered] = &[
    Answered { n: 2, says: "An owner may put a castaway out to die, for its own use", how: "it may not (`put_out_heard`)", shown: "#341" },
    Answered { n: 6, says: "That a wrongdoer bears the doubt is a premise made for defence", how: "it follows from two that weren't (`follows_from_two`)", shown: "#482" },
    Answered { n: 8, says: "Whoever can pay may wrong others", how: "to pay is no leave (`to_pay_is_no_leave`); what is left is that the certain loss may be less than what was lost", shown: "#477, #481" },
    Answered { n: 8, says: "Who answers for what somebody was threatened into was left open", how: "the one that threatened, then the hand (`then_the_hand`)", shown: "#478" },
    Answered { n: 8, says: "One state had two verdicts, by how it was described", how: "one verdict (`one_state_one_verdict`)", shown: "#408" },
    Answered { n: 8, says: "Two tables disagreed over one act", how: "mended", shown: "#409" },
    Answered { n: 9, says: "Infants are left out", how: "they are a kind of their own, and whoever harms one lastingly wrongs it (`only_three`)", shown: "#188" },
    Answered { n: 9, says: "A death is owed nothing", how: "the care is owed that would have stood in for what the blow took (`never_short`). What is left is that the life itself has no price", shown: "#399" },
];
