//! The model itself, as data: what it supposes, what follows, what it costs, who can refuse what, and what may be done to whom (#623).
//! **Goal of the project (the author, 2 January 2027):** whatever belongs to the model is said here or in a function, and held together by the compiler and the tests. The pages are printed from it. So whether the model is consistent can be asked without reading a page.
//! What each sentence, rule and decision says of a case is code: ../../justify/src/second (`premises.rs`, `tables.rs`, `decided.rs`, `faculties.rs`, `priorities.rs`).

use crate::{check, grounds::{self, Stands}, result, Id, Id::*};
use std::collections::BTreeSet;
use Group::*;

/// One of the eleven.
pub struct Sentence { pub n: u32, pub name: &'static str, pub ledger: &'static [Id], pub says: &'static str }

/// Who has to grant a premise.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Group {
    /// whoever claims that a rule is right
    Claimed,
    /// it can be refused, and title goes with it
    Goods,
    /// the same, on the older road by the first test
    GoodsByTheFirstTest,
    /// it can be refused, and it is about force, guardians, or what uses a body
    Force,
    /// whoever grants some others
    Follows,
    /// nothing rests on it now
    Unused,
}

pub struct Without { pub id: Id, pub is: Group, pub says: &'static str, /// why it is granted, what is left without it, what it follows from, or why it isn't used
    pub then: &'static str }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Part { Body, Force, Owed }

pub struct Follows { pub of: Part, pub row: &'static str, pub says: &'static str, pub lean: &'static [&'static str], pub results: &'static str }

pub struct Refused { pub which: &'static str, pub then: &'static str, pub consistent: &'static str }

pub struct Conduct { pub what: &'static str, pub robot: &'static str, pub drone: &'static str }

pub struct Step { pub has: &'static str, pub rests: &'static str, pub not_yet: &'static str, pub off: &'static str }

pub struct Fault { pub of: u32, pub counts: &'static str, pub kind: &'static str, pub now: &'static str }

pub struct Exception { pub x: &'static str, pub rule: &'static str, pub except: &'static str, pub rests: &'static str, pub kind: &'static str }

/// Somebody that refuses a premise and contradicts nothing (#599, #606, #612, #616, #622).
pub struct Critic { pub says: &'static str, /// what it has to refuse, wherever it disagrees
    pub refuses: &'static [Id], pub results: &'static [u32] }

/// A place at which a premise that can be refused says something (#587, #592, #599).
pub struct Place { pub asks: &'static str, pub of: &'static [Id], pub settled: Settled }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Settled {
    /// it can't be refused there: this premise or result has an answer
    By(u32),
    /// it can, by the critic of that number in `CRITICS`
    Open(usize),
    /// it can, by somebody who is none of the critics; and it reaches nothing that the place of that number in `PLACES` doesn't reach as well (#489, #592)
    Within(usize),
}
use Settled::*;

/// Four critics. Each contradicts nothing.
pub const CRITICS: &[Critic] = &[
    Critic { says: "need goes first", refuses: &[R17, R19, R31, R39], results: &[592, 596, 616] },
    Critic { says: "what is gone is gone", refuses: &[R21, R37], results: &[588, 592, 612] },
    Critic { says: "nobody may use force, not even against an attack", refuses: &[R7, R31], results: &[599, 606, 622] },
    Critic { says: "only whoever has argued already counts", refuses: &[R8], results: &[304, 599, 606] },
];

/// Every place that was looked at.
pub const PLACES: &[Place] = &[
    Place { asks: "does walking off let a thing go, if one can surely spare it?", of: &[R5, R23], settled: Within(1) },
    Place { asks: "may want end a use of what its owner surely never needs?", of: &[R17, R19, R31, R37, R23], settled: Open(0) },
    Place { asks: "may want shut the last cup, before anybody has begun?", of: &[R31, R35, R39], settled: Open(0) },
    Place { asks: "is what a wrong has used up owed for?", of: &[R21, R37], settled: Open(1) },
    Place { asks: "may an attack be met with force at all?", of: &[R7], settled: Open(2) },
    Place { asks: "may one be silenced for good that never spoke so far?", of: &[R8], settled: Open(3) },
    Place { asks: "may an attack be met when it is over?", of: &[R7], settled: By(196) },
    Place { asks: "with more than is enough?", of: &[R7], settled: By(557) },
    Place { asks: "may a sleeper be silenced?", of: &[R8], settled: By(193) },
    Place { asks: "may it be forbidden to look after one that can't argue yet?", of: &[R9], settled: By(304) },
    Place { asks: "does a word count that was got by threatening a wrong?", of: &[R10], settled: By(588) },
    Place { asks: "does a thing that was let go stay shut?", of: &[R12], settled: By(204) },
    Place { asks: "may whoever speaks from a thing be sent elsewhere to finish?", of: &[R13], settled: By(263) },
    Place { asks: "does a harm count that nobody did with its hands?", of: &[R14], settled: By(426) },
    Place { asks: "is a thing open while its owner is silent, if it may come to need it?", of: &[R23], settled: By(573) },
    Place { asks: "is a thing that nobody uses shut by a word?", of: &[R27], settled: By(314) },
];

/// The eleven sentences that the small model supposes, in the words of docs/core.md. What each says of a case is a function in ../../justify/src/second/premises.rs, and in Lean in lean/Core.lean.
pub const SENTENCES: &[Sentence] = &[
    Sentence { n: 1, name: "Being heard", ledger: &[R33, R18], says: "A claim that a rule is right is open only if by that rule no act of another's ends the way to object that one has. Whoever attacks has such a way, to stop. And nobody is made unable to object for good; unless every rule leaves somebody so. *Who that is, the sentences on wrongs (5) and on parts (8) say.*" },
    Sentence { n: 2, name: "Only what tells against it", ledger: &[R37], says: "What a rule says of an act turns only on what tells against the act, and on whether one could object by it." },
    Sentence { n: 3, name: "Let me finish", ledger: &[R17, R19], says: "Whoever may begin to argue from a thing may finish there, whatever happens and whatever others do meanwhile, and nobody else may stop that till then. A use that would stop another's isn't covered." },
    Sentence { n: 4, name: "Arguing finds, it doesn't make", ledger: &[R23], says: "Whose a thing is doesn't turn on who happens to be arguing. *It is a clause of 2, if who is arguing isn't among what tells against an act (`blind_from_grounds`, #516).*" },
    Sentence { n: 5, name: "No right from a wrong", ledger: &[R21], says: "A forbidden act gives its doer nothing, and takes no claim from anybody else. (Whoever's proof was burnt has its claim still, though it can't show it.) *For who may use a thing this follows from 2, 3, 4 and 6 (`title_from_less`, #490); it is a premise for what is owed.*" },
    Sentence { n: 6, name: "Letting go", ledger: &[R5], says: "One lets a thing go by leaving it or handing it over, and by nothing that others do. The last thing that one can speak with isn't let go so." },
    Sentence { n: 7, name: "What others can tell", ledger: &[R25], says: "What is permitted turns only on what others can tell." },
    Sentence { n: 8, name: "Acts, not circumstances", ledger: &[R31], says: "Nobody answers for what it had no part in: not by an act, nor by its word, nor by a thing it keeps. *So where one of two has to go without for good, it isn't one whose leave still runs, nor one that the other's own act brought to this* (#406, #550). *Where neither had a part, no rule could spare both, and the thing is its owner's:* it was first (3), let nothing go (6), and loses nothing by a wrong of somebody else's (5), #455. One had a part, though, if it knew that it would come to this, could have given the thing back in time and didn't, or hid that it couldn't; who was only careless owes for it, and while its leave runs no more than that (#411). It is for good only if something is lost that can't be made good: whoever can wait gives a borrowed voice back when the time is up, and may ask for it again (#408)." },
    Sentence { n: 9, name: "No blame for what can't be done", ledger: &[R20], says: "A rule is at fault for leaving somebody out only if some other rule would serve that one *and* all whom this one serves. Numbers aren't weighed." },
    Sentence { n: 10, name: "The least that is enough", ledger: &[R28], says: "Force goes no further than it takes to stop the act, and lasts no longer than the act. (*This follows from 3, and where one way leaves a voice and the other doesn't from 1,* `excess_is_late`, #516, #557. *It is no premise of its own since #558, and is kept as a sentence.*) And it puts on nobody a loss that no goods can make up for, so as to spare another a lesser one (*what counts as such a loss is a decision,* #167). (What is owed to somebody that is lost by that very wrong otherwise is had from all its doer's goods, the last too, and never from its body, #456.) To be told to go, or to leave off, is such a loss for whoever dies of it and is worse off than without the act that brought it there." },
    Sentence { n: 11, name: "Whoever made the doubt bears it", ledger: &[R15], says: "Where something can't be told because of a wrong, that falls on its doer. *This follows from 5 and 8 (`follows_from_two`, #482), and is kept as a sentence since it is used so often.*" },
];

/// Who has to grant each premise, and what is left for whoever refuses it: the tables of docs/a-priori.md.
pub const WITHOUT: &[Without] = &[
    Without { id: R3, is: Claimed, says: "a norm that forbids its own being put forward is refuted", then: r#"it is what "to refute" means here; the denier uses it when it points to a contradiction of ours"# },
    Without { id: R20, is: Claimed, says: "a failure counts only if some rule would succeed", then: "ought implies can" },
    Without { id: R25, is: Claimed, says: "what is permitted turns on what others can tell", then: "a norm is there to be followed; one may still say that proof is for a court" },
    Without { id: R33, is: Claimed, says: "everybody keeps a way to object", then: "whoever claims to be right relies on its errors coming out (`body_from_openness`, #202); it takes that a claim is open only if the rule claimed leaves it open. Whoever says that it has *found* its rule right grants that (`any_method`, #485), and so does whoever *wants to find out* (`wants_to_find_out`, #539); whoever guesses and leaves it at that doesn't" },
    Without { id: R5, is: Goods, says: "one lets go only by dropping or giving", then: "whoever loses hold loses title (`r5_needed`), against R21 and R31; or walking off is letting go, against neither (`only_an_act`, #270). Others can tell that somebody walked off, so nothing tells against it but that it cuts off whoever isn't done; and it reaches only what can surely be spared (#489)" },
    Without { id: R13, is: Goods, says: "a claim is answered with what it was made from (its second part)", then: "a thing is open once the act is plainly over (`answer_apart`, `seen_end_passes`). For whoever grants that one must be sure before it sends a speaker elsewhere, it follows (`by_its_word`, #263)" },
    Without { id: R23, is: Goods, says: "arguing finds and doesn't make", then: "a thing is one's only while one argues from it (`arguing_only_passes`). That one has *found* the model wrong doesn't grant it: a rule can be found, and its verdict still turn on who argues (#487). Whoever has said once that a thing is its own doesn't need it (`three_ways`, #245). It differs from title only where the user is silent (`differ_in_silence`, #270), and there it gives a leave that ends when it is told, or that shuts its ears (`only_by_surprise`, #276)" },
    Without { id: R31, is: Goods, says: "acts count, and not circumstances", then: "need counts (`always_yields`, `without_an_act`). Once a use has rightly begun R17, R19 and R23 do its work (`lasts`, #273). At the first taking R26 or R27 does it too (`proviso_refuses`), or that it makes no difference whether want came just before or just after (`want_never_shuts`, #275). A ground for it, for whoever grants that a loss lies on whoever moves it: #239. It is needed there only against whoever surely takes more than it will ever need, or for want that is counted by how soon it comes (#391). *And only against want that the owner can tell of:* that a claim ends by a want which nobody could have told it falls by R25 (#549)" },
    Without { id: R35, is: Goods, says: r#"the answer that counts is "you would stop a use that was rightly begun""#, then: "need, or the world in common, or an equal start (#199, #212). For whoever asks to be let alone with what it has it follows, but for need at the first taking (`let_alone_title`, #262). Whoever grants that one who rightly begins may finish whatever happens can refuse it only by refusing R5, R21 or R23, or by saying that the moment at which want came decides (`only_title`, #279)" },
    Without { id: R37, is: Goods, says: "the verdict turns only on what tells against an act", then: "something may tell *for* an act too (`only_that`). If that is to forbid what nothing tells against, it forbids every idle act (`one_idle_act`, #270). What tells for an act tells against stopping it; with one rule for both, and what is forbidden open to being stopped, the first half follows (`nothing_against`, #486). *What can be refused is that need isn't weighed:* by what is sure it reaches only what is surely to spare, and by what is likely it reaches further, and acts unsure against one that did nothing (#488)" },
    Without { id: R39, is: Goods, says: "a loss is told by one measure, for a use that ends and for a chance that is gone", then: r#"need first until somebody has begun, and a limit on title set by need, which each go by two measures (`two_that_mix`, #325). It leaves "only a loss that ends a hearing counts" (`heard_is_one_question`, #327)"# },
    Without { id: R12, is: GoodsByTheFirstTest, says: "lapsed claims leave no trace", then: r#""the first binds, then the later one wins" (`fresh_start_needed`)"# },
    Without { id: R17, is: GoodsByTheFirstTest, says: "proposals are counted as acts", then: "a thing for a set time (`term_ends`)" },
    Without { id: R19, is: GoodsByTheFirstTest, says: "what is permitted may not be stopped", then: "permissions without claims (`liberty_without_claim`). That one may finish (with R17) is needed as a premise only for what one can surely spare; for the rest it follows from R33, R37 and want told without the thing (`finish_what_one_needs`, #393), and nothing has to be granted on whether being put out ends a use (`no_lawful_keeper`, #448)" },
    Without { id: R21, is: GoodsByTheFirstTest, says: "a forbidden act settles nothing (with half of R31: only a permitted act changes whose a thing is, `only_rightful`, #289)", then: "present possession (`settled_needed`). For what somebody had in use it follows (#392): the loss that tells against a taking goes on while the thing is kept (`keeping_like_taking`), if one may finish whatever others do (R17, R19) and only what tells against an act counts (R37). *For who may use a thing it follows from being let finish whatever others do (`title_from_less`, #490)*" },
    Without { id: R27, is: GoodsByTheFirstTest, says: "openness yields only to security", then: "nobody may take up what nobody has used (`none_rival`), beyond what arguing takes (#312). Much less rests on it than did: owners in common fall by R19 and R24 as soon as anybody comes later (`finish_or_ask`), and whoever shuts a thing by a word has nothing to name that my use brings it (`word_loses_no_use`, #314)" },
    Without { id: R7, is: Force, says: "an attacker can't object to force up to its own act's degree, while it acts", then: "later force, with the same consistency (`lasting_not_unique`); a reason against that is being heard (#196)" },
    Without { id: R8, is: Force, says: "an argument not yet begun may not be prevented", then: "whoever can't argue yet has no protection by this road; doubt gives it another (#139). And then whoever raises the next ones can make any rule right, by seeing to it that nobody who would object ever speaks (#304)" },
    Without { id: R9, is: Force, says: "making a drone able to argue stays possible", then: "a protection of drones that forbids looking after them" },
    Without { id: R14, is: Force, says: "what silences a body uses it, whatever the instrument", then: "only a touch counts (#40)" },
    Without { id: R1, is: Follows, says: "a dialogue binds later ones", then: "the test with R12 (#32)" },
    Without { id: R2, is: Follows, says: "a participant's means are its alone meanwhile", then: "R19 with F4 (#63)" },
    Without { id: R4, is: Follows, says: "dialogues don't lapse", then: "R13 with R5 (#33)" },
    Without { id: R6, is: Follows, says: "one may resist being silenced", then: "R26 with F10, where force can be measured (#97)" },
    Without { id: R7_2, is: Follows, says: "whoever did wrong owes the loss", then: "R5 with R21, read of what one is entitled to (#124)" },
    Without { id: R10, is: Follows, says: "a threat to a good counts as pressure", then: "F8, for a robot that holds for another; else a reading" },
    Without { id: R11, is: Follows, says: "one rule for all goods", then: "R16 with F9" },
    Without { id: R15, is: Follows, says: "whoever made a doubt by its wrong bears it", then: "R21 with R31 to R33, where the wrong alone made it (#482); refused with them, whoever acts bears every doubt, and an attack that is paused may not be met (#156, #179)" },
    Without { id: R16, is: Follows, says: "a dialogue relies on what it uses", then: "R17 with publicity" },
    Without { id: R18, is: Follows, says: "nobody is deprived of its place to argue", then: "for bodies R33; for places the premises of title (#154)" },
    Without { id: R22, is: Follows, says: "every use is secure, argued from or not", then: "R19, R23 and F9 (#70)" },
    Without { id: R24, is: Follows, says: "a use may go on until let go", then: "publicity, R17, R19, R21, R23 and R25 (#79)" },
    Without { id: R26, is: Follows, says: "what takes nothing protected is permitted", then: "R27 with F9 (#100)" },
    Without { id: R28, is: Follows, says: "no more force than is enough", then: "R17 with R19, and R33 (#557); which of two lasting losses is the graver is decided (#167). No premise any more (#558)" },
    Without { id: R29, is: Follows, says: "an act doesn't shield what must be taken to stop it", then: "R21 with R19, where the attacker can still be heard (#160, #162)" },
    Without { id: R30, is: Follows, says: "nothing is forbidden idly", then: "R34, with the answers for conditions (#194)" },
    Without { id: R34, is: Follows, says: "every prohibition is answered", then: "R33 with R37 (#204)" },
    Without { id: R36, is: Follows, says: "a pause ends no use", then: "the second part of R13 with R23 (#201)" },
    Without { id: R7_1, is: Unused, says: "the exemption lasts", then: "a rival: consistent, and not adopted" },
    Without { id: R7_3, is: Unused, says: "restraint until settlement", then: "not needed since #169" },
    Without { id: R18_1, is: Unused, says: "one room is kept open to all", then: "not asked of owners since #154; a community may adopt it" },
    Without { id: R32, is: Unused, says: "an objection counts whoever makes it", then: "not needed for bodies since #202" },
    Without { id: R38, is: Unused, says: "a norm binds only whom it leaves able to find and check it", then: "no verdict needs it since #554, and the author let it go; whoever grants anybody a thing against strangers has granted each its body (`one_claim_is_enough`, #553)" },
];

/// What follows from the eleven sentences: the tables of docs/core.md, sections 3 to 5.
pub const FOLLOWS: &[Follows] = &[
    Follows { of: Part::Body, row: "a", says: "**Each body is its robot's**, all of it: one can object without a second kidney, but nobody can take it without using the body it is in", lean: &["every_body", "no_part_alone"], results: "#193, #206" },
    Follows { of: Part::Body, row: "b", says: "**First use gives title.** What nobody has is open to whoever comes (as said below section 2), and what somebody rightly began to use is its own until it lets go", lean: &["title_from_grounds"], results: "#283" },
    Follows { of: Part::Body, row: "c", says: "Want that was there before the first use changes nothing, unless one can name what tells against beginning and not against going on", lean: &["from_going_on", "names_the_moment"], results: "#283" },
    Follows { of: Part::Body, row: "d", says: "**No tribute and no forced service.** That somebody didn't pay or didn't serve is no act that force could stop", lean: &["no_tribute"], results: "#197" },
    Follows { of: Part::Body, row: "e", says: "What tells against a taking tells against the keeping, for as long as the thing is kept", lean: &["keeping_like_taking"], results: "#392" },
    Follows { of: Part::Body, row: "f", says: "No wrong takes from a stranger what is its own, and only its doer can lose by it", lean: &["nobody_gets", "only_the_doer"], results: "#295" },
    Follows { of: Part::Body, row: "g", says: "Old wrongs: a thing may be taken back only by those among whom its owner surely is, and as less can be told fewer may", lean: &["who_may_reclaim", "time_narrows"], results: "#223" },
    Follows { of: Part::Force, row: "a", says: "**One may resist an attack until it stops.** The attacker can be heard by stopping, and its victim can't", lean: &["some_force", "attack_unshielded"], results: "#160" },
    Follows { of: Part::Force, row: "b", says: "Killing answers only a wrong that would itself end somebody's arguing, never one against goods", lean: &["lethal_ceiling", "could_have_stopped"], results: "#164, #402" },
    Follows { of: Part::Force, row: "c", says: "No force takes a kind of loss that the wrong wouldn't", lean: &["proportion"], results: "#167" },
    Follows { of: Part::Force, row: "d", says: "Nobody uninvolved is left worse off", lean: &["must_be_sure"], results: "#174" },
    Follows { of: Part::Force, row: "e", says: "Whoever is a danger by no act of its own may be held and not killed", lean: &["blameless_only", "own_act_and_not_blame"], results: "#163, #480" },
    Follows { of: Part::Force, row: "f", says: "Whoever comes late to a fight may kill neither, and may hold both, if both were seen to strike, until it can ask", lean: &["late_may_kill_none", "both_alike"], results: "#346" },
    Follows { of: Part::Force, row: "g", says: "Nobody is put out of a place to die, unless somebody else couldn't be heard if it stayed; and one whose leave still runs, or that its owner's own act brought to this, not even then (#550). An owner that ended its other place by its own act since doesn't count as such; if it was by a slip and the other came in by a wrong, it does (#473). Of several that each chose a step, the one goes that knowingly took the step after which too little was left (#498, #500)", lean: &["put_out_heard", "back_iff", "you_go_iff", "whoever_chose_goes"], results: "#341, #455, #462, #473, #498" },
    Follows { of: Part::Owed, row: "a", says: "**Whoever did the wrong bears the loss.** On any other rule somebody that did none bears part of it, or somebody gains by it", lean: &["falls_on_doer", "else_innocent"], results: "#124" },
    Follows { of: Part::Owed, row: "b", says: "The wrongdoer pays first, then whoever had a part and did no wrong, then the loss stays with the victim, and it never falls on a stranger", lean: &["falls_in_turn"], results: "#370 (1)" },
    Follows { of: Part::Owed, row: "c", says: "A harm to a body is answered in goods, by what would stand in for what was lost, and never by the like harm", lean: &["no_body_answer"], results: "#119" },
    Follows { of: Part::Owed, row: "d", says: "**For a death too:** what the blow took is owed for, until its victim would surely be gone, and where that is in doubt it goes on (11). Whoever takes more never owes less", lean: &["more_never_less", "never_short"], results: "#397, #399" },
    Follows { of: Part::Owed, row: "e", says: "Whoever had a part, could tell and could have averted a harm answers for it by paying. Nobody is made to work", lean: &["neglect", "nothing_to_stop"], results: "#361, #378" },
    Follows { of: Part::Owed, row: "f", says: "Claims go in turn, and go along with what a debtor gives away. It keeps what it needs so as to live and be heard, unless its victim is in want by that very wrong", lean: &["turn_unique", "never_lost", "doer_goes_without"], results: "#136, #129, #337" },
    Follows { of: Part::Owed, row: "g", says: "In a deal, what was shown to the other is due, and may be taken as far as others can tell it too. What was only meant isn't a term", lean: &["as_it_was_shown", "shown_is_term"], results: "#365, #401" },
];

/// What whoever takes the eleven takes as well: docs/core.md, section 6.
pub const COSTS: &[&str] = &[
    "**Somebody may starve beside a full store**, and its owner has wronged nobody (`put_back`, #237).",
    "**A castaway has no place of its own.** It may use an empty one only if nobody has it, or by its owner's leave (#563). Once inside it isn't put out to die. But its owner may stop the air it supplies (`stop_giving`, #349).",
    "**One that surely never will argue is a good**, a human no less than an animal. Doubt protects it, and certainty doesn't (#145). *It rests on what (3b) rests on:* that nothing tells against an act but a loss to somebody who can object. Whoever protects such a being for its own sake, since it feels, say, refuses that. That is consistent, and leaves title and all the rest as they are (#334); it has to say which marks count, and nothing here chooses one.",
    "**A guardian may kill somebody that only wants to live**, where that one would kill a blameless danger to save itself (`one_goes`, #398).",
    "**The life of whoever is killed has no price.** The care is owed, and pain that nothing would have relieved isn't answered (`no_price`, #119).",
    "**Whoever defends itself where nobody sees it**, and can show nothing, answers as if it had attacked (#372).",
    "**A people that surely was robbed gets nothing** if it can't show who its heirs are (`time_narrows`, #223).",
];

/// Who may refuse which of the eleven, and what stands then: docs/core.md, section 7.
pub const REFUSED: &[Refused] = &[
    Refused { which: "1", then: "a claim is open if one answers whatever reaches one", consistent: "yes; and by it whoever silences everybody has the most open claim. *Not for one that says it has found its rule right* (`any_method`, #485); it can only guess" },
    Refused { which: "1, read as a promise", then: "everybody has to be left a way, provided if need be", consistent: "yes, for a community that keeps a room open; title then ends at that room (`owned_leaves_none`)" },
    Refused { which: "2", then: "something may tell *for* an act too, such as need", consistent: "yes, as weighing: what tells for an act tells against stopping it. If one has to be sure who loses more, this reaches only what is surely to spare, also for all others who might be given it (#492); if what is likely will do, everybody's store (#488). That nothing is forbidden for nothing follows without 2, if what is forbidden may be stopped (`nothing_against`, #486)" },
    Refused { which: "3, for what is surely to spare", then: "who lacks may take what is surely more than its holder could need", consistent: "yes. *This is the strongest rival.* It has to know how long the holder will live, what it may need at worst, and how many may come into its care; with enough owners nothing is to spare (`it_stands`, `enough_owners`, #395). *And that the rest will last:* stores have burned, so of what might save its holder nothing is surely to spare (`saves_me_too`, #573). Nor is what would save another, as it can be swapped for what saves its holder (#593). *On whose claim it is, it need differ from this model in one case only:* another has the thing in hand, and dies without it (#528). *Or it denies that what is mine doesn't stop being mine by what befell somebody else* (#534, #541)" },
    Refused { which: "4", then: "a thing is one's own only while one argues from it", consistent: "yes, for things, though one has found one's rule right (#487); one who is silent loses what it has, unless anybody speaks for it" },
    Refused { which: "5", then: "whoever holds a thing has it", consistent: "yes, for one that says that wrongdoers owe nothing" },
    Refused { which: "6", then: "whoever walks off, or loses hold, has let go", consistent: "yes, for what can surely be spared; what one can't be heard without isn't lost so, by 1 (#489)" },
    Refused { which: "7", then: "what is permitted may turn on what nobody can tell", consistent: "yes; then nobody can follow it" },
    Refused { which: "8", then: "want, or being able to help, may make one answer", consistent: "yes; an air pump once started may never be stopped (`never_stop`, #349)" },
    Refused { which: "9", then: "no rule at all is without fault, as soon as there is too little for all", consistent: "yes" },
    Refused { which: "10", then: "a wrongdoer may be harmed for what is over", consistent: "yes, with an exception to being heard, for wrongdoers" },
    Refused { which: "11", then: "the victim bears the doubt", consistent: "only with 5 or 8 refused as well (#482)" },
];

/// What may be done to whom: the table of docs/rules.md. The six questions (`SIX` in justify) come to the same in every case of the table on conduct.
pub const CONDUCT: &[Conduct] = &[
    Conduct { what: "**It attacks, now**", robot: "what the attack would take from others, and no more; killed only where a life is at stake (#160, #162, #164)", drone: "held, or harmed if only that saves a life or a limb; never killed (#163, #188)" },
    Conduct { what: "**An attack that may be only paused**", robot: "held until that is seen; no more (#169)", drone: "held (#188)" },
    Conduct { what: "**It is a danger by no wrong of its own, surely**", robot: "held or harmed, never killed (#163)", drone: "the same" },
    Conduct { what: "**It may be a danger**", robot: "nothing; it may be asked, and kept off what is others' (#156, #185)", drone: "held, where what is at stake can't be made good (#188)" },
    Conduct { what: "**It is at another's thing without leave, by its own wrong**", robot: "kept off, or put out, if it is surely left no worse than without that act (#226, #246). To be put out where it may die, or if it may be left worse: only where a life is surely lost otherwise (#157, #341)", drone: "as in the next row, since nothing a drone does is its own wrong" },
    Conduct { what: "**It is there without leave, by no wrong of its own** (it came in while the owner was away, was brought, or was washed in, #288)", robot: "put out when the owner needs the thing, if surely left no worse than without that act (#246, #247); where it may die, only if somebody else would surely be lost if it stayed (#341), and didn't itself choose the step that left it so (#498)", drone: "the same, but not by its guardian (#247)" },
    Conduct { what: "**It is there by the owner's act, or by a leave that still runs** (a guest, one taken in, one born there)", robot: "put out only where it can live, and never struck for being there (#157). *One that knew it, could have gone in time and wouldn't, or hid that it couldn't, is there by its own wrong* (#410); one that was careless isn't, and owes for its stay (#411). *Once its leave is over,* and if its host's own act didn't bring it to this, it goes like one that a wave threw in: only if somebody else would die otherwise (#550). *It knew* if it was told, whether or not it listened, or if it is shown to have seen it (#412). If its host dies of its staying, it owes for that only if it could have gone (#413)", drone: "the same; where somebody keeps it, too (#247)" },
    Conduct { what: "**For its own sake, when it can't be asked**", robot: "not against its word; it has to lose less by it (#181, #186)", drone: "the same, and what it says is no bar" },
    Conduct { what: "**By its guardian**", robot: "–", drone: "whatever costs it nothing lasting, and whatever nothing else surely beats, an operation on a doubt too (#187, #437); it may not keep others from bringing it to arguing where that surely costs the guardian nothing (#274)" },
];

/// What may be done to a thing: the second table there.
pub const THINGS: &[(&str, &str)] = &[
    ("**It is surely about to do harm**", "stopped (#160)"),
    ("**It may do harm**", "stopped where what is at stake can't be made good, and nobody at risk agreed to it or does the like (#182, #184)"),
    ("**It is another's, who is away**", r#"left alone, unless the owner has given leave, or let it be seen that it does: an open shop, a path with a bench (#563, #365). It needs no reason for its "no", and its silence is no leave (#222)"#),
    ("**It is another's, who needs it or would find it used up**", "left alone (#194)"),
    ("**Somebody argues from it, in its own right**", "left to it until it, or its guardian, says that it is done; unless its use is surely over, or taking it is what stops its attack (#263, #267)"),
    ("**It was lent, and somebody argues with it as with a part of itself**", "given back when the time is up, if it only speaks with it and can wait. If it would lose something for good by that, or reasons with the part and can't be sure to have one again: as soon as it has been heard, or something else at hand will do, and paid for till then (#292, #408)"),
    ("**It was taken without leave, and somebody argues with it as with a part of itself**", "the same. Where neither it nor the owner can wait: given back, by whoever stole it and by one that got it in good faith, whatever that one gave up for it (#298, #345 (1), #455)"),
    ("**Somebody at the door says that it is its own, or that it is owed by whoever has it**", "let in, if it says what no stranger could have known, would die before that can be checked, there is air for all, and whoever has the room doesn't surely know it to be false. It gets a room by that and no bread, and puts nobody out (#344, #345 (3)). With too few berths: what is sure first, none left empty, and among equals whoever has the ship chooses (#347)"),
    ("**Food that was found**", "as what is another's, also if it would rot (#563)"),
    ("**It surely was let go, or nobody is left whose it is**", "used, and used up (#223)"),
];

/// From "I may speak now" to "this is mine, and I may sell it": the steps of docs/routes.md.
pub const STEPS: &[Step] = &[
    Step { has: "**I may use my body while I speak.**", rests: "that I am speaking (F1, F3)", not_yet: "anything about you, or about later", off: "by claiming nothing for others (#202, #265)" },
    Step { has: "**Each body is its robot's,** asleep or awake.", rests: "R23, R32, R33 (#193); or R1–R3 by the first test (#1); or that somebody has a thing against strangers (#553)", not_yet: "anything about things", off: "by a norm that binds only some" },
    Step { has: "**I may use what nobody has.** A permission.", rests: "R26 or R27 (#95, #100, #109)", not_yet: "that you mustn't stop me (`liberty_without_claim`, #63)", off: r#""it belongs to all, ask first" (#126)"# },
    Step { has: "**While I use it, you may not stop me.** A claim.", rests: "R19 (#63)", not_yet: "that I may use it again", off: r#""only as long as nobody needs it""# },
    Step { has: "**I may finish what I began,** whatever happens.", rests: "R17, R19 (#79, #273)", not_yet: "what counts as finished", off: "a set time for each use (#78)" },
    Step { has: "**It stays mine between uses.**", rests: "R25 with R36, R18, R15, R5, R6 (#195); or both parts of R13 with R23 (#85); or, of what one has argued from, that whoever sends me elsewhere has to be sure that elsewhere will do (#263)", not_yet: "that others keep off what I don't need clear", off: r#""the use is plainly over""# },
    Step { has: "**To have begun first is what counts,** and not who needs it more.", rests: "R37 (#283); or R35 (#194, #262); or R31 (#110)", not_yet: "how much of it", off: "let having begun tell for a use, and only against want that came later (#287, #321)" },
    Step { has: "**You may not use it at all.**", rests: "that each use of yours would stop one of mine: R19, R27 (#112)", not_yet: "the corners I never used (#112)", off: "– ; *this is a fact about the thing, and often isn't so*" },
    Step { has: "**I may lend it and have it back.**", rests: "R5, R24 (#82)", not_yet: "that I may part with it for good", off: "–" },
    Step { has: "**I may give or sell it, and then it is yours.**", rests: "R5, that it was handed over by my act and freely (#20, #356); that what it was for came (#367)", not_yet: "when a sale on credit passes, against a later buyer (C1, C8)", off: "a promise passes it on its day (C2, #375)" },
    Step { has: "**Whoever takes or breaks it owes me.**", rests: "R5, R21 (#124), and that a claim reaches goods (R7″, #129)", not_yet: "the debtor's last (#326), and what can't be known (#115)", off: "loss lies where it falls" },
    Step { has: "**I may leave it to whom I like.**", rests: "*nothing we have.* A will is a convention (#137)", not_yet: "–", off: "what its owner leaves without a will is open to all but the killer (#148)" },
];

/// What a result counts as a fault of a rule (#364): docs/exceptions.md.
pub const FAULTS: &[Fault] = &[
    Fault { of: 64, counts: "a rule that gives nobody anything of what is open", kind: "shuts", now: "stands" },
    Fault { of: 72, counts: "an order of hearings that leaves out one that could have been heard as well", kind: "shuts", now: "stands" },
    Fault { of: 164, counts: "force that ends somebody's arguing, or an attack that does, where the other choice wouldn't", kind: "lets", now: "stands" },
    Fault { of: 167, counts: "the same for each kind of loss that counts", kind: "lets", now: "stands" },
    Fault { of: 183, counts: "to let a danger be kept, or be stopped, at the cost of what can't be made good", kind: "lets", now: "stands" },
    Fault { of: 198, counts: "a hold without an end, where another rule leaves nobody without", kind: "lets", now: "stands" },
    Fault { of: 317, counts: "a thing that nobody has, shut to all, while somebody needs it to be heard", kind: "shuts", now: "stands" },
    Fault { of: 341, counts: "to put somebody out to die, where it might have stayed and all be heard", kind: "lets", now: "stands" },
    Fault { of: 215, counts: "to stop one that starves from taking bread", kind: "shuts from another's", now: "withdrawn" },
    Fault { of: 233, counts: "the same for a lesser need than life", kind: "shuts from another's", now: "withdrawn" },
    Fault { of: 234, counts: "the same, each time anew", kind: "shuts from another's", now: "withdrawn" },
    Fault { of: 346, counts: "that one of two dies while a helper stands by", kind: "left undone", now: "rests on #182 instead" },
    Fault { of: 355, counts: "that a patient might have been spared by making its surgeon finish", kind: "left undone", now: "withdrawn" },
];

/// The exceptions that there are, and what each rests on (#359): docs/exceptions.md.
pub const EXCEPTIONS: &[Exception] = &[
    Exception { x: "X1", rule: "R18: nobody takes the body one argues with", except: "one that attacks may be stopped, while it does", rests: "R33, R25", kind: "premise" },
    Exception { x: "X2", rule: "#156: whoever acts has to be sure", except: "not where the other's wrong made the doubt", rests: "R15", kind: "premise" },
    Exception { x: "X3", rule: "#156: whoever acts has to be sure", except: "that an attack on a life is its doer's own act is taken for granted until shown otherwise (#149, #177)", rests: "R6", kind: "premise" },
    Exception { x: "X4", rule: "#146: ask before striking", except: "not where the answer would surely come too late (#150, #366)", rests: "X2", kind: "premise" },
    Exception { x: "X5", rule: "R33: somebody has to be heard", except: "not where every rule leaves somebody without", rests: "R20", kind: "premise" },
    Exception { x: "X6", rule: "#17: a claim reaches all that its debtor has", except: "not the last it lives by and speaks from (#326)", rests: "R33", kind: "premise" },
    Exception { x: "X7", rule: "#326: a debtor's last is left to it", except: "not towards a victim in want by that very wrong (#337)", rests: "X5, #124", kind: "premise" },
    Exception { x: "X8", rule: "#288: whoever has no leave may be put out", except: "not to die of it (#341)", rests: "R33", kind: "premise" },
    Exception { x: "X9", rule: "#341: nobody is put out to die", except: "but where somebody else couldn't be heard if it stayed, and didn't itself choose the last step to that (#498)", rests: "X5", kind: "premise" },
    Exception { x: "X10", rule: "#129: a claim goes along with a gift", except: "it waits while somebody lives in it (#352)", rests: "X8", kind: "premise" },
    Exception { x: "X11", rule: "#82: a body is touched only by leave", except: "one that can't be asked may be helped, if it is surely no worse for it (#181, #366)", rests: "R30, R33", kind: "premise" },
    Exception { x: "X12", rule: "#156: whoever acts has to be sure", except: "a danger may be stopped on a doubt, if the stop can be made good (#182, #183)", rests: "#164, #124", kind: "premise" },
    Exception { x: "X13", rule: "#115: the certain loss is owed, meant or not", except: "not for what came by way of nature, and nobody could tell (#290)", rests: "R25", kind: "premise" },
    Exception { x: "X14", rule: "#115: the certain loss is owed", except: "of what grew afterwards by itself, not more than it would have cost its victim to avert it (#133, #366, #370 (2))", rests: "C12", kind: "convention" },
    Exception { x: "X15", rule: "#113: nobody uses up what is another's", except: "found food that surely spoils before its owner could have it (#346) *(given up: #563)*", rests: "R30", kind: "premise" },
    Exception { x: "X16", rule: "#156: whoever acts has to be sure", except: "a helper that can't tell who began may hold both (#346)", rests: "#372, X12", kind: "premise" },
    Exception { x: "X17", rule: "#298: whoever got another's voice keeps it if it would be left worse", except: "not if the one it was taken from is silent without it, whether a thief has it or somebody in good faith (#345 (1), #455)", rests: "X5, #124", kind: "premise" },
];

/// What doesn't hold together in the model. `proved`: the names of the theorems.
pub fn faults(proved: &BTreeSet<&str>) -> Vec<String> {
    let mut bad = vec![];
    // every result and every premise that a text names is there
    let mut texts: Vec<(String, &str)> = vec![];
    texts.extend(SENTENCES.iter().map(|s| (format!("sentence {}", s.n), s.says)));
    texts.extend(WITHOUT.iter().flat_map(|w| [(format!("without {}", w.id.printed()), w.says), (format!("without {}", w.id.printed()), w.then)]));
    texts.extend(FOLLOWS.iter().flat_map(|f| [(format!("what follows, {:?} {}", f.of, f.row), f.says), (format!("what follows, {:?} {}", f.of, f.row), f.results)]));
    texts.extend(COSTS.iter().enumerate().map(|(i, c)| (format!("cost {}", i + 1), *c)));
    texts.extend(REFUSED.iter().flat_map(|r| [(format!("refused, {}", r.which), r.then), (format!("refused, {}", r.which), r.consistent)]));
    texts.extend(CONDUCT.iter().flat_map(|c| [(c.what.into(), c.what), (c.what.into(), c.robot), (c.what.into(), c.drone)]));
    texts.extend(THINGS.iter().flat_map(|t| [(t.0.into(), t.0), (t.0.into(), t.1)]));
    texts.extend(STEPS.iter().flat_map(|s| [(s.has.into(), s.rests), (s.has.into(), s.not_yet), (s.has.into(), s.off)]));
    texts.extend(EXCEPTIONS.iter().flat_map(|e| [(e.x.into(), e.rule), (e.x.into(), e.except), (e.x.into(), e.rests)]));
    for (of, text) in &texts {
        bad.extend(check::numbers(text).into_iter().filter(|n| result(*n).is_none()).map(|n| format!("model.rs, {of}: there is no #{n}")));
        bad.extend(text.split('`').skip(1).step_by(2).filter(|w| w.contains('_') && w.chars().all(|c| c.is_ascii_lowercase() || c == '_' || c.is_ascii_digit()) && !proved.contains(w)).map(|w| format!("model.rs, {of}: no theorem `{w}`")));
    }
    // what follows is proved, and a result named beside it has the proof
    for f in FOLLOWS {
        for name in f.lean.iter().filter(|n| !proved.contains(*n)) {
            bad.push(format!("model.rs, what follows, {:?} {}: no theorem `{name}`", f.of, f.row));
        }
    }
    // the eleven are numbered through, and none of them stands on a premise that isn't used
    for (i, s) in SENTENCES.iter().enumerate() {
        if s.n as usize != i + 1 || s.ledger.iter().any(|p| matches!(grounds::stands(*p), Stands::Beside)) {
            bad.push(format!("model.rs, sentence {}: out of order, or on a premise that isn't used", s.n));
        }
    }
    // who has to grant a premise is said here in words, and in `grounds::stands` for the count
    for w in WITHOUT {
        let fits = match w.is {
            Claimed => grounds::stands(w.id) == Stands::Granted,
            Goods | GoodsByTheFirstTest | Group::Force => grounds::stands(w.id) == Stands::Refusable,
            Group::Follows => matches!(grounds::stands(w.id), Stands::Follows(_)) || w.id == R10,
            Unused => !matches!(grounds::stands(w.id), Stands::Refusable | Stands::Granted),
        };
        if !fits {
            bad.push(format!("model.rs: {} is called {:?}, and grounds.rs has it as {:?}", w.id.printed(), w.is, grounds::stands(w.id)));
        }
    }
    let here: Vec<Id> = WITHOUT.iter().map(|w| w.id).collect();
    for p in crate::premises::ALL.iter().filter(|p| p.of == crate::Kind::Readings) {
        if here.iter().filter(|h| **h == p.id).count() != 1 {
            bad.push(format!("model.rs: {} has to be in `WITHOUT` once", p.id.printed()));
        }
    }
    // whoever refuses a premise refuses one that can be refused; each that can be has a place; each open place has its critic, who refuses a premise that is asked there
    for c in CRITICS {
        bad.extend(c.refuses.iter().filter(|p| grounds::stands(**p) != Stands::Refusable).map(|p| format!("model.rs, \"{}\": {} can't be refused", c.says, p.printed())));
        bad.extend(c.results.iter().filter(|n| result(**n).is_none()).map(|n| format!("model.rs, \"{}\": there is no #{n}", c.says)));
    }
    for p in Id::EACH.iter().filter(|p| grounds::stands(**p) == Stands::Refusable) {
        if !PLACES.iter().any(|q| q.of.contains(p)) {
            bad.push(format!("model.rs: {} can be refused, and no place is named at which", p.printed()));
        }
    }
    for p in PLACES {
        let fits = match p.settled {
            By(n) => result(n).is_some(),
            Open(c) => CRITICS.get(c).is_some_and(|c| c.refuses.iter().any(|r| p.of.contains(r))),
            Within(at) => PLACES.get(at).is_some_and(|q| matches!(q.settled, Open(_)) && q.of.iter().any(|r| p.of.contains(r))),
        };
        if !fits {
            bad.push(format!("model.rs, \"{}\": neither settled by a result nor refused by a critic who refuses a premise asked there", p.asks));
        }
    }
    bad.extend((0..CRITICS.len()).filter(|c| !PLACES.iter().any(|p| p.settled == Open(*c))).map(|c| format!("model.rs: nowhere does \"{}\" refuse anything", CRITICS[c].says)));
    bad.extend(FAULTS.iter().filter(|f| result(f.of).is_none()).map(|f| format!("model.rs, faults: there is no #{}", f.of)));
    bad
}

/// At how many places something can be refused.
pub fn open_places() -> usize {
    PLACES.iter().filter(|p| !matches!(p.settled, By(_))).count()
}
