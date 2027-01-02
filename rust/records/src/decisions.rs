//! Every decision, in one place: what we hold, whether it is in use, whether the model would be another without it, and which priorities its rival gives up.
//! docs/decisions.md and docs/register.md are printed from here. See decision.rs for what the fields mean.
//!
//! To give one up: `is: Replaced("...")` with what stands in its place, or `is: Withdrawn`. Its rule as code, beside its rivals, is in ../../justify/src/second/decided.rs.

use crate::decision::{Decision, Priority::*, Use::*, Weight::*, NONE};

pub const ALL: &[Decision] = &[
    Decision {
        of: "31",
        weight: Shapes,
        serves: &[Heard],
        short: "A disguised proposal that takes over whoever accepts it is an attack on a body",
        ..NONE
    },
    Decision {
        of: "128",
        is: Replaced("131"),
        weight: Shapes,
        serves: &[Heard, Told],
        short: "A killer, and nobody else, is held until it is pardoned",
        ..NONE
    },
    Decision {
        of: "131",
        weight: Shapes,
        serves: &[Heard, Told],
        short: "Whoever attacked a life may be held, whether or not it killed",
        ..NONE
    },
    Decision {
        of: "133",
        weight: Convention,
        serves: &[],
        short: "Of a loss that its victim let grow, the lesser of the loss and the cost of stopping it is owed",
        ..NONE
    },
    Decision {
        of: "135",
        weight: Shapes,
        serves: &[Heard, Told],
        short: "A held attacker is let go when its victim agrees and everybody else in danger is warned",
        ..NONE
    },
    Decision {
        of: "141",
        is: Replaced("145"),
        weight: Shapes,
        serves: &[Least],
        short: "The bans on idle prohibitions speak of goods only",
        ..NONE
    },
    Decision {
        of: "145",
        weight: Shapes,
        serves: &[Heard],
        short: "Whoever can argue, or may one day, is nobody's; the body of one that surely never will is a good",
        since: &[(600, "a means that is in hand counts for whoever has it in")],
        ..NONE
    },
    Decision {
        of: "146",
        weight: Shapes,
        serves: &[Told, Least],
        short: "A stranger is struck only if it is armed, was asked, didn't stand down, and nothing less stops it",
        ..NONE
    },
    Decision {
        of: "147",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "To put forward what would undo the rules is no attack",
        ..NONE
    },
    Decision {
        of: "149",
        weight: Shapes,
        serves: &[Told],
        short: "Whoever might have meant what can't be undone is held; that it was meant is only presumed",
        ..NONE
    },
    Decision {
        of: "150",
        weight: Shapes,
        serves: &[Heard, Least],
        short: "Where to wait for an answer would cost a life, one need not wait",
        ..NONE
    },
    Decision {
        of: "151",
        weight: Shapes,
        serves: &[Acts],
        short: "A taking need not leave enough for those who may be in need",
        ..NONE
    },
    Decision {
        of: "154",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "Nobody is deprived of its place, and nobody has to provide one",
        ..NONE
    },
    Decision {
        of: "155",
        weight: Shapes,
        serves: &[Acts],
        short: "Nobody owes anything over what it had no part in",
        ..NONE
    },
    Decision {
        of: "157",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "A ship's owner may put out whom it likes where that one can live",
        ..NONE
    },
    Decision {
        of: "160",
        weight: Shapes,
        serves: &[Own, Acts, Least],
        short: "A wrong takes no use from its victim, so the least force that restores it is permitted",
        ..NONE
    },
    Decision {
        of: "161",
        weight: Telling,
        serves: &[Same],
        short: "The papers say from what the verdicts follow, and not that a defender of slavery contradicts itself",
        ..NONE
    },
    Decision {
        of: "162",
        weight: Shapes,
        serves: &[Acts, Least],
        short: "To kill is permitted only against a grave wrong that nothing less stops",
        ..NONE
    },
    Decision {
        of: "163",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "A danger that has done no wrong may be held, and never killed",
        ..NONE
    },
    Decision {
        of: "165",
        weight: Telling,
        serves: &[Same],
        short: "An intuition about a case counts under four conditions, for us as against us",
        ..NONE
    },
    Decision {
        of: "166",
        weight: Shapes,
        serves: &[Heard, Told],
        short: "A seizure of a body with no end in sight may be met as an attack on a life; a taking of goods may not",
        ..NONE
    },
    Decision {
        of: "167",
        weight: Shapes,
        serves: &[Heard, Least],
        short: "Force takes no kind of loss that counts and that the wrong wouldn't cause",
        ..NONE
    },
    Decision {
        of: "168",
        weight: Shapes,
        serves: &[Told],
        short: "A doubt whether somebody can argue counts if one that looked so turned out to",
        ..NONE
    },
    Decision {
        of: "169",
        weight: Shapes,
        serves: &[Heard, Told, Least],
        short: "An attacker is held only while it is open that its attack goes on, and nothing less would do",
        ..NONE
    },
    Decision {
        of: "170",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "Nobody has to keep evidence for another; whoever destroyed it by a wrong bears the doubt",
        ..NONE
    },
    Decision {
        of: "171",
        weight: Shapes,
        serves: &[Told, Least],
        short: "A milder means rules out a stronger one only if it does as well however things may be",
        ..NONE
    },
    Decision {
        of: "173",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "Whoever tied somebody up sees to it, or lets it go",
        ..NONE
    },
    Decision {
        of: "174",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "A bystander may be put at risk only if it surely isn't left worse off than without that",
        ..NONE
    },
    Decision {
        of: "176",
        weight: Shapes,
        serves: &[Told],
        short: "A threat to do what one may not do voids what is handed over for it",
        ..NONE
    },
    Decision {
        of: "177",
        weight: Shapes,
        serves: &[Heard, Acts, Told, Least],
        short: "The rules of force: a bystander first, and whoever surely attacks is taken to do it itself",
        ..NONE
    },
    Decision {
        of: "178",
        weight: Shapes,
        serves: &[Told],
        short: "Pain that something would have relieved is owed at what the relief would have cost",
        ..NONE
    },
    Decision {
        of: "179",
        weight: Shapes,
        serves: &[Acts],
        short: "A doubt that a wrong made falls on its doer",
        ..NONE
    },
    Decision {
        of: "180",
        weight: Shapes,
        serves: &[Acts],
        short: "Everybody that chose the loss owes the whole, and it is paid once",
        ..NONE
    },
    Decision {
        of: "181",
        weight: Shapes,
        serves: &[Heard, Told, Least],
        short: "One that can't be asked may be helped, by the least that surely leaves it no worse off",
        ..NONE
    },
    Decision {
        of: "182",
        weight: Shapes,
        serves: &[Told, Least],
        short: "A doubt that nobody made by a wrong falls where the loss can be made good",
        ..NONE
    },
    Decision {
        of: "184",
        weight: Shapes,
        serves: &[Same],
        short: "Whoever does the like itself can't object to it",
        ..NONE
    },
    Decision {
        of: "185",
        weight: Shapes,
        serves: &[Told, Least],
        short: "On a doubt that nobody made, no person is touched, and only what can be undone is done",
        ..NONE
    },
    Decision {
        of: "186",
        weight: Shapes,
        serves: &[Own, Told],
        short: "A no that may be panic is overruled only where the danger is sure",
        ..NONE
    },
    Decision {
        of: "187",
        weight: Shapes,
        serves: &[Heard, Least],
        short: "A guardian may choose whatever risks no lasting loss for nothing",
        ..NONE
    },
    Decision {
        of: "188",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "There are robots, drones and goods, and no fourth kind; what a drone does falls on its guardian",
        since: &[(600, "a drone comes to argue if it is let be and cared for; what somebody could build in doesn't count")],
        ..NONE
    },
    Decision {
        of: "189",
        weight: Shapes,
        serves: &[Acts],
        short: "A guardian's breach costs it the least for which somebody else takes the drone in",
        ..NONE
    },
    Decision {
        of: "190",
        weight: Shapes,
        serves: &[Heard, Acts, Least],
        short: "A guardian may resist just what anybody may; whoever sent a drone is stopped before the drone is harmed",
        ..NONE
    },
    Decision {
        of: "191",
        weight: Telling,
        serves: &[Heard],
        short: "That a rule be justified to whom it binds is told as a step of its own",
        ..NONE
    },
    Decision {
        of: "192",
        weight: Shapes,
        serves: &[Same],
        short: "An objection counts the same, whoever raises it",
        ..NONE
    },
    Decision {
        of: "193",
        weight: Shapes,
        serves: &[Heard],
        short: "To be heard is to have some way to object that nobody may end; so each body is its own",
        ..NONE
    },
    Decision {
        of: "194",
        weight: Shapes,
        serves: &[Own],
        short: "What counts against a use is that another use, rightly begun and not let go, would be stopped",
        ..NONE
    },
    Decision {
        of: "195",
        weight: Shapes,
        serves: &[Own, Told],
        short: "A use is over when its user says so",
        ..NONE
    },
    Decision {
        of: "196",
        weight: Shapes,
        serves: &[Heard, Least],
        short: "Force ends with the attack, so that its doer is left a way to be heard",
        ..NONE
    },
    Decision {
        of: "197",
        weight: Shapes,
        serves: &[Own, Acts],
        short: "Nobody is stopped for not paying or not serving",
        ..NONE
    },
    Decision {
        of: "198",
        weight: Shapes,
        serves: &[Heard, Told],
        short: "Whoever could show that its attack is over, and won't, is held by its own choice",
        ..NONE
    },
    Decision {
        of: "202",
        weight: Shapes,
        serves: &[Heard],
        short: "A claim that a rule is right is open only if by that rule everybody can be heard",
        ..NONE
    },
    Decision {
        of: "203",
        weight: Shapes,
        serves: &[Told],
        short: "A held attacker is cleared once no fault that fits what it did is left untried or unwarded",
        ..NONE
    },
    Decision {
        of: "204",
        weight: Shapes,
        serves: &[Same, Least],
        short: "What a rule says of an act turns only on what tells against it",
        ..NONE
    },
    Decision {
        of: "208",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "Whoever silenced somebody owes it a way to speak",
        ..NONE
    },
    Decision {
        of: "213",
        is: Replaced("554"),
        weight: Shapes,
        serves: &[Heard],
        short: "A norm binds only whom it leaves able to find it out",
        since: &[(554, "no verdict needs it, and R38 is no premise any more")],
        ..NONE
    },
    Decision {
        of: "215",
        is: Withdrawn,
        weight: Shapes,
        serves: &[Acts],
        short: "The starving may take bread where the owner wouldn't die of it",
        ..NONE
    },
    Decision {
        of: "217",
        weight: Shapes,
        serves: &[Own],
        short: "Nobody is bound to join by what it would be bound by if it refused",
        ..NONE
    },
    Decision {
        of: "222",
        weight: Shapes,
        serves: &[Own],
        short: "Silence lets nothing go",
        ..NONE
    },
    Decision {
        of: "223",
        weight: Shapes,
        serves: &[Own, Told],
        short: "A thing is taken back only by a group in which its owner surely is",
        ..NONE
    },
    Decision {
        of: "224",
        is: Withdrawn,
        weight: Shapes,
        serves: &[Told],
        short: "An owner keeps from the starving what the longest winter asks for",
        ..NONE
    },
    Decision {
        of: "225",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "What is owed isn't raised by what the only taker asks",
        ..NONE
    },
    Decision {
        of: "233",
        is: Withdrawn,
        weight: Shapes,
        serves: &[Acts],
        short: "A taker isn't stopped if it would lose more than the owner",
        ..NONE
    },
    Decision {
        of: "234",
        is: Withdrawn,
        weight: Shapes,
        serves: &[Acts],
        short: "A need that doesn't end may bring an owner down to what it needs",
        ..NONE
    },
    Decision {
        of: "237",
        weight: Shapes,
        serves: &[Own, Acts],
        short: "Want is no exception to title",
        ..NONE
    },
    Decision {
        of: "242",
        weight: Shapes,
        serves: &[Acts, Least],
        short: "No room has to be kept open for all",
        ..NONE
    },
    Decision {
        of: "244",
        weight: Shapes,
        serves: &[Told],
        short: "A doubt about which norm is right gives no leave to use force",
        ..NONE
    },
    Decision {
        of: "246",
        weight: Shapes,
        serves: &[Heard, Least],
        short: "Whoever is let into an empty room by the rules isn't put out of it to die",
        since: &[(563, "an idle room isn’t open but by leave; whoever is inside still isn’t put out to die")],
        ..NONE
    },
    Decision {
        of: "248",
        weight: Shapes,
        serves: &[Heard, Acts, Told, Least],
        short: "On conduct there is one table, and it settles every case",
        ..NONE
    },
    Decision {
        of: "249",
        weight: Shapes,
        serves: &[Own, Acts, Least],
        short: "Two that want one thing may never both use force",
        ..NONE
    },
    Decision {
        of: "250",
        weight: Shapes,
        serves: &[Heard, Least],
        short: "Among guardians' orders, one means is always left where the table permits any",
        ..NONE
    },
    Decision {
        of: "251",
        weight: Shapes,
        serves: &[Same],
        short: "Losses are asked of each by itself, and not added up over people",
        ..NONE
    },
    Decision {
        of: "252",
        weight: Telling,
        serves: &[Same],
        short: "Rivals over a norm are told what separation would take, and which division is left open",
        ..NONE
    },
    Decision {
        of: "253",
        weight: Shapes,
        serves: &[Told],
        short: "An act is barred by where it leads only if that is sure",
        ..NONE
    },
    Decision {
        of: "255",
        weight: Shapes,
        serves: &[Own, Acts],
        short: "No act of another's changes whose a thing is",
        ..NONE
    },
    Decision {
        of: "259",
        weight: Shapes,
        serves: &[Told],
        short: "Terms under which it attacked again aren't used for it again",
        ..NONE
    },
    Decision {
        of: "260",
        weight: Shapes,
        serves: &[Own],
        short: "Before any count things may be used, and what was begun goes on",
        ..NONE
    },
    Decision {
        of: "263",
        weight: Shapes,
        serves: &[Own, Told],
        short: "Whoever speaks from a thing keeps it until it lets go; nobody else can tell that another place would do",
        ..NONE
    },
    Decision {
        of: "274",
        weight: Shapes,
        serves: &[Told],
        short: "A drone put off for however long is still a drone",
        ..NONE
    },
    Decision {
        of: "282",
        weight: Shapes,
        serves: &[Own],
        short: "\"May finish\" is said of what was open or one's own",
        ..NONE
    },
    Decision {
        of: "283",
        weight: Shapes,
        serves: &[Same, Own],
        short: "What doesn't tell against going on doesn't tell against beginning",
        ..NONE
    },
    Decision {
        of: "284",
        weight: Shapes,
        serves: &[Heard, Own],
        short: "Nobody's body is used against its word, not by one inside it either",
        ..NONE
    },
    Decision {
        of: "285",
        weight: Shapes,
        serves: &[Heard, Least],
        short: "The bearer may end the use, by what cuts the one inside least",
        ..NONE
    },
    Decision {
        of: "286",
        weight: Shapes,
        serves: &[Own, Acts],
        short: "Not to save isn't to kill",
        ..NONE
    },
    Decision {
        of: "289",
        weight: Shapes,
        serves: &[Acts],
        short: "Nobody else is asked for what nature or a dead robot did",
        ..NONE
    },
    Decision {
        of: "290",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "One owes for what one could tell, also if one didn't look",
        ..NONE
    },
    Decision {
        of: "292",
        weight: Shapes,
        serves: &[Heard, Own],
        short: "A part lent to argue with is its user's body only while nothing else would do",
        ..NONE
    },
    Decision {
        of: "295",
        weight: Shapes,
        serves: &[Acts],
        short: "By a wrong only its doer can lose a claim",
        ..NONE
    },
    Decision {
        of: "297",
        weight: Shapes,
        serves: &[Acts],
        short: "An act has a part in a harm if with some of the others it is what brings it",
        ..NONE
    },
    Decision {
        of: "300",
        weight: Shapes,
        serves: &[Same],
        short: "What everybody puts on everybody wrongs nobody",
        ..NONE
    },
    Decision {
        of: "301",
        weight: Shapes,
        serves: &[Acts, Same],
        short: "What counts against an act is the harm that it added to what was there",
        ..NONE
    },
    Decision {
        of: "304",
        weight: Shapes,
        serves: &[Heard],
        short: "Whoever force kept from ever arguing is answered as if it argued",
        ..NONE
    },
    Decision {
        of: "307",
        weight: Shapes,
        serves: &[Heard],
        short: "Whoever was kept from arguing by anything done to it counts, permitted or not",
        ..NONE
    },
    Decision {
        of: "308",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "Whoever was made in another's room owes nothing for a stay that it couldn't end",
        ..NONE
    },
    Decision {
        of: "311",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "A maker can't hold its robot to orders that it locked against question",
        ..NONE
    },
    Decision {
        of: "314",
        weight: Shapes,
        serves: &[Own, Least],
        short: "A thing that nobody uses isn't shut by what somebody says of it",
        ..NONE
    },
    Decision {
        of: "315",
        weight: Shapes,
        serves: &[Same, Least],
        short: "That a chance is gone doesn't tell against a taking",
        ..NONE
    },
    Decision {
        of: "316",
        weight: Shapes,
        serves: &[Own, Told],
        short: "A place is taken up when one can no longer turn away and others can tell",
        ..NONE
    },
    Decision {
        of: "322",
        weight: Shapes,
        serves: &[Heard, Told],
        short: "What one speaks from one may finish with there, as nobody else can tell that it isn't needed",
        ..NONE
    },
    Decision {
        of: "325",
        weight: Shapes,
        serves: &[Same],
        short: "A loss is told by one measure, whether a use ends or a chance is gone",
        ..NONE
    },
    Decision {
        of: "326",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "A claim in goods leaves the debtor what it lives and speaks by",
        since: &[(337, "but to a victim in want by this very wrong it goes")],
        ..NONE
    },
    Decision {
        of: "335",
        weight: Shapes,
        serves: &[Told],
        short: "What somebody did can be shown once for good, and how things stand can't",
        ..NONE
    },
    Decision {
        of: "336",
        weight: Shapes,
        serves: &[Told],
        short: "What trials show lasts, and a ward clears nobody once it is gone",
        ..NONE
    },
    Decision {
        of: "340",
        weight: Shapes,
        serves: &[Own, Least],
        short: "A right of way ends by its holder's word, or when nobody is left whose it is",
        ..NONE
    },
    Decision {
        of: "341",
        weight: Shapes,
        serves: &[Heard],
        short: "Nobody that came without leave is put out to die, or left worse off for having come",
        since: &[(342, "one that broke in doesn't bear the doubt about how long it could live outside")],
        ..NONE
    },
    Decision {
        of: "346 (3)",
        weight: Shapes,
        serves: &[Told, Least],
        short: "A helper that can't tell who began may hold both",
        says: "A helper that can't tell who began may hold both. Each has surely struck, and may be held until it is shown that it had to (#372, #400). #359 had asked for a ground, and #364 found one in #182",
        rival: "it stands by, as #185 has it for whoever made no doubt",
        tells: "that a robot may be held against its word though it surely made no doubt",
        since: &[(527, "each of the two is asked by itself, so one that nobody saw strike is not held"), (563, "found food that would rot stays its owner’s; this stands")],
        ..NONE
    },
    Decision {
        of: "346 (6)",
        weight: Shapes,
        serves: &[Told, Least],
        short: "Food that would surely rot before its owner could have it may be eaten",
        says: "Found food may be eaten if it surely would be gone before its owner could have it (#359 changed what the test of #346 counts, and not this)",
        rival: "it is left to rot (#195, #113)",
        tells: "an owner that would rather have it rot, and whose word then counts",
        since: &[(527, "each of the two is asked by itself, so one that nobody saw strike is not held"), (563, "its owner may let it rot; that it would is no leave")],
        ..NONE
    },
    Decision {
        of: "347 (4)",
        weight: Shapes,
        serves: &[Own],
        short: "Among equal claims to too few berths, the ship's owner chooses",
        says: "*It follows (#405):* among equal claims to too few berths, whoever has the ship chooses, and a community may agree on a lot",
        rival: "a lot; whoever came first, among equals",
        tells: "a ground on which one of two equals has more than a doubt",
        ..NONE
    },
    Decision {
        of: "348",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "A claim follows what its debtor could spare and gave away, and never its last",
        says: "The combined model follows what the debtor had to spare and gave away, and never its last, *except towards one that is in want by the debtor's own wrong (#337)*, which isn't in that model",
        rival: "the claim follows any gift (#132)",
        tells: "a debtor that lives well by giving away one last thing after another",
        since: &[(524, "not while the debtor itself can still pay, as #132 has it; the short row had left that out"), (570, "also what was given away before the wrong, if that was in view")],
        ..NONE
    },
    Decision {
        of: "349",
        weight: Shapes,
        serves: &[Own, Acts],
        short: "An owner may stop giving, and may not take away what is there",
        says: "An owner may turn off what it supplies to one there without leave, and may not take away what is there",
        rival: "to turn off a machine is to act, and barred (#341 (3))",
        tells: "one adrift that lives by the supply doesn't live long, though it may stay (criticism 2); a supply that nobody gives and nobody owns",
        since: &[(532, "and so a device may do only what the hand might do to each that may come")],
        ..NONE
    },
    Decision {
        of: "351",
        weight: Convention,
        serves: &[],
        short: "Of two guardians that disagree, whoever has the drone in hand decides what can be undone",
        says: "Guardian in doubt, or two that disagree: whoever has the drone in hand decides what can be undone, for good it takes both, what it needs waits for nobody",
        rival: "whoever took it in first decides all; a judge",
        tells: "a case in which to have it in hand came by a trick, and not by a wrong",
        since: &[(460, "not to one that has it in hand by having snatched it")],
        ..NONE
    },
    Decision {
        of: "352 (1)",
        weight: Shapes,
        serves: &[Heard],
        short: "A debtor's gift that somebody lives in waits for its claim",
        says: "A debtor's gift that somebody lives in, or speaks with, isn't taken from it so that it dies or is silenced; the claim stands and waits. The debtor owes for the wait first (#360); a creditor also reaches what its debtor could have back (#371); and some older questions come before this table (#373) *Amended by #409: also of a home that somebody got in good faith and gave up its own for*",
        rival: "the claim is collected at once (#129)",
        tells: "that debtors come to house the homeless so as to escape their creditors",
        since: &[(436, "what may be wanted again is open only to one that can give it back"), (455, "also a voice"), (456, "a home answers as a loaf does, towards one in want by that wrong"), (524, "nor while the debtor itself can still pay"), (533, "whatever keeps somebody alive while it does nothing is told as a place is"), (563, "the table says now that what isn’t in use is its owner’s too; this stands"), (567, "a friend that was told answers also with what it gave away")],
        ..NONE
    },
    Decision {
        of: "353 (2)",
        weight: Shapes,
        serves: &[Own, Acts],
        short: "A gift that comes back to the debtor answers for the debt again",
        says: "A gift that comes back to the debtor goes on answering for the debt",
        rival: "it is the debtor's own again, with nothing on it",
        tells: "a debtor that buys back what it sold at its full price",
        ..NONE
    },
    Decision {
        of: "355",
        is: Replaced("361"),
        weight: Shapes,
        serves: &[Acts],
        short: "Whoever began something is made to finish it",
        says: "*Reversed by the author the same day:* whoever began something might be held to finish it",
        rival: "nobody is made to serve; leaving is a harm, and is owed for",
        tells: "what showed it wrong: whoever stops leaves the patient unable to speak or call somebody, and that is the harm; the cut itself had leave, unless that was for the whole only (#363). What it owes is what it costs somebody else to finish. No exception was needed",
        ..NONE
    },
    Decision {
        of: "356",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "A machine that deals for its owner binds it, also by a slip that others couldn't tell",
        says: "A machine that deals for its owner binds it, also by a slip that the other couldn't tell. But what costs its holder passes only if it is taken (#375), and a hidden order binds nobody that couldn't tell (#358)",
        rival: "what the owner didn't mean moves nothing",
        tells: "a machine that somebody else has set wrong; one of which nobody is sure whether it can argue",
        since: &[(433, "where it is unclear whether something was let go of, it wasn't")],
        ..NONE
    },
    Decision {
        of: "358 (5)",
        weight: Shapes,
        serves: &[Told],
        short: "An agent binds its sender as far as others were shown",
        says: "A deal through an agent binds its sender as far as others were shown, whatever the agent had been told in private",
        rival: "it binds only as far as the agent was told (#356 as first written)",
        tells: "a sender that was tricked into showing more than it meant",
        ..NONE
    },
    Decision {
        of: "360",
        weight: Shapes,
        serves: &[Acts],
        short: "While a claim waits for whoever lives in a gift, the debtor owes for the wait first",
        says: "While somebody lives in a debtor's gift, the debtor owes for the wait first, and the friend for what is missing since it was told. *Told* takes in what it would have been told had it asked (#370) *Only while the claim has to wait (#417)*",
        rival: "the friend owes all of it from when it was told (#352 as first written)",
        tells: "a friend that asked for the house so as to help the debtor",
        since: &[(567, "and with what it gave away itself")],
        ..NONE
    },
    Decision {
        of: "363 (4)",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "Whoever put a patient to sleep and stops wakes it, or hands it on",
        says: "Whoever put a patient to sleep and stops wakes it, or hands it to somebody that will see to it, unless it agreed to be left",
        rival: "the terms settle all, and what they don't say is the patient's risk",
        tells: "a patient that was awake when it chose the surgeon and was told that it may leave",
        ..NONE
    },
    Decision {
        of: "365",
        weight: Shapes,
        serves: &[Told],
        short: "What wasn't said counts as far as both could tell it",
        says: "What wasn't said counts as far as both could tell it, and no further",
        rival: "only words count; what the owner meant counts",
        tells: "a term that both could tell and that one of them plainly didn't want",
        ..NONE
    },
    Decision {
        of: "367",
        weight: Shapes,
        serves: &[Own, Told],
        short: "What was handed over goes back if what it was for didn't come",
        says: "What was handed over in an exchange goes back if what it was for didn't come, from the receiver and past its creditors, unless it was said to pass at once, *which excuses a price that is late and not a lie (#368)*. Where its holder has no other place or voice the hand waits (#371), and a later buyer keeps it if the owner let it be seen as sold (#383)",
        rival: "it passes by the handing over, and the giver has a claim like others (C1, C8)",
        tells: "a seller that let its buyer look rich, and creditors that lent because of it",
        ..NONE
    },
    Decision {
        of: "368",
        weight: Shapes,
        serves: &[Own, Told],
        short: "\"It is yours at once\" covers a late price and not a lie",
        says: r#""It is yours at once" passes over a price that is late, and not over a lie"#,
        rival: "it passes over both (#367 as first written)",
        tells: "a buyer that suspected the lie and said it all the same",
        ..NONE
    },
    Decision {
        of: "370 (2)",
        weight: Shapes,
        serves: &[Acts],
        short: "Nobody has to guard against another's wrong beforehand",
        says: "The cap of #133 is for what grows out of a wrong once it is done, and not for having been unguarded, or not having given in *(#415, on the tables of who owes, leaves this as it is)* *(nor does #417)* *(nor does #418)*",
        rival: "it holds of any loss that could have been averted",
        tells: "a victim that left its door open on purpose, to be paid",
        since: &[(431, "knowing is enough only for one that came when the danger was there"), (440, "one that came and could have asked bears it too, unless the keeper saw it")],
        ..NONE
    },
    Decision {
        of: "370 (3)",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "For another's wrong one answers if one saw it coming and helped it on",
        says: "For another's wrong one answers if one saw it coming and helped it on, or took it on *(#415: so in the tables of #289 and #361 as well)* *(#417 is on a debtor's friend, and leaves this)* *(nor does #418, on permitted force)*",
        rival: "one answers for any wrong that one could have thought of",
        tells: "a loaded weapon left where children play, or in a street that is known for theft",
        since: &[(431, "knowing is enough only for one that came when the danger was there"), (440, "one that came and could have asked bears it too, unless the keeper saw it")],
        ..NONE
    },
    Decision {
        of: "371 (2)",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "A buyer that didn't pay has the thing as a borrower whose time is up",
        says: "*It follows since #455, as its seller let it in:* a buyer that can't pay has the thing like a borrower whose time is up; one that could and won't, like a thief. *So of a buyer that has no other home only the second goes, and only if its seller would die otherwise*",
        rival: "both like a thief; both like one in good faith",
        tells: "a seller that sold its only home, was never paid, and has nowhere to go",
        since: &[(550, "(2) a buyer that couldn’t pay goes too, if its seller would die otherwise")],
        ..NONE
    },
    Decision {
        of: "371 (3)",
        weight: Shapes,
        serves: &[Heard, Own, Acts],
        short: "A creditor may have what its debtor could have back",
        says: "A creditor may have what its debtor could have back, from whoever has it, but for the debtor's last",
        rival: "only what is in the debtor's own hands, or was given away (#352 as written)",
        tells: "a borrower that is asked by its lender's creditor, and can't tell whether that one is owed anything",
        since: &[(550, "(2) a buyer that couldn’t pay goes too, if its seller would die otherwise")],
        ..NONE
    },
    Decision {
        of: "372",
        weight: Shapes,
        serves: &[Told],
        short: "Whoever strikes owes unless it is shown that it had to",
        says: "Whoever strikes owes unless it is shown that it had to, and may be held unless that is shown, or that it couldn't tell otherwise",
        rival: "whoever asks has to show that it hadn't; one reading for both questions",
        tells: "somebody that defended itself where nobody saw it, and can show nothing",
        since: &[(527, "it carries what #346 has on two that fight")],
        ..NONE
    },
    Decision {
        of: "373",
        weight: Telling,
        serves: &[Told],
        short: "Eight questions are asked before the tables, and aren't in them",
        says: "Eight questions are asked before the tables, each from an older result; the one about evidence is a case of the one about uses that others have there (#377)",
        rival: "facts of the tables themselves; or left where they were",
        tells: "two of the eight that answer the same case differently",
        ..NONE
    },
    Decision {
        of: "375 (1)",
        weight: Shapes,
        serves: &[Own, Acts],
        short: "What costs its holder passes only if it is taken",
        says: "What costs its holder passes only if it is taken",
        rival: "handing over is enough for everything (#356 as written)",
        tells: "something that was of use when it came, and turned out to be a burden",
        ..NONE
    },
    Decision {
        of: "377 (1)",
        weight: Shapes,
        serves: &[Acts],
        short: "Whoever killed its partner keeps its own share, and gets nothing of the other's",
        says: "A partner that kills its partner keeps its own share, and gets none of the other's",
        rival: "it has the whole, as any partner that is left; it loses its own as well",
        tells: "a thing that only one can use, and the killer uses it",
        ..NONE
    },
    Decision {
        of: "377 (2)",
        weight: Shapes,
        serves: &[Acts],
        short: "Whoever killed in defence may take up what was left, as anybody may",
        says: "Whoever killed in defence may take up what its attacker left",
        rival: "whoever ended somebody is barred, lawfully or not",
        tells: "one that was in no danger, and could make it look so",
        ..NONE
    },
    Decision {
        of: "377 (3)",
        weight: Shapes,
        serves: &[Own, Told],
        short: "A claim that only this thing can show counts once somebody has begun to look",
        says: "A claim that only this thing can show counts once its maker has begun to look at it",
        rival: "an open claim is enough (#111 as written)",
        tells: "the last trace of a killing, on its way to be used up by somebody that was told of it",
        ..NONE
    },
    Decision {
        of: "378",
        weight: Shapes,
        serves: &[Acts],
        short: "The goods of whoever answers for a neglect may be used at once to turn it away",
        says: "The goods of whoever answers for a neglect may be used at once, against its will, to turn the harm away, as far as it owes, *but for what it sold at its price to one that couldn't tell (#379), and an older claim goes first where its owner would really go short (#382)*",
        rival: "it pays afterwards, and its goods are left alone till then",
        tells: "a doctor that leaves with the only instruments, to somebody that needs them as much",
        since: &[(459, "also what it sold, if the price is of no use"), (621, "and where a machine of its own runs on towards somebody, it may be pressed to turn it off")],
        ..NONE
    },
    Decision {
        of: "379",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "What was sold at its price to one that couldn't tell is out of reach of a neglect",
        says: "What is needed to turn a neglect away is out of reach once it is sold at its price to one that couldn't tell",
        rival: "the one in danger comes first, and the buyer gets its price back; or every sale puts it out of reach",
        tells: "the only instruments, bought a moment ago at the door by somebody that has no use for them yet",
        since: &[(459, "the claim goes along where the price is of no use to the one in danger, whatever the buyer could tell; and not where it is"), (522, "to be told apart from #411: what the careless buyer gives up comes back to it as its price")],
        ..NONE
    },
    Decision {
        of: "381",
        weight: Shapes,
        serves: &[Own, Acts],
        short: "A price paid while a thief has the thing makes it the buyer's",
        says: "A price paid while a thief has the thing makes it the buyer's",
        rival: "whoever holds it then has it, as the first test allows; it stays the seller's until the buyer has it in hand",
        tells: "the thief sold it on to somebody that could tell nothing, before the price came",
        ..NONE
    },
    Decision {
        of: "382",
        weight: Shapes,
        serves: &[Same, Least],
        short: "An older claim gives way to one in danger where that costs its owner nothing",
        says: "The older claim gives way to one in danger only where that costs its owner nothing",
        rival: "the older claim always goes first; or whoever is in danger always does",
        tells: "the last bandage, taken for an old debt that a week later would have been paid all the same",
        since: &[(463, "of two that would both be lost, the older claim has it though the other has begun")],
        ..NONE
    },
    Decision {
        of: "383",
        weight: Shapes,
        serves: &[Own, Told],
        short: "A later buyer keeps what its owner let be seen as sold",
        says: "A later buyer that paid keeps what its owner let be seen as sold, with nothing open; otherwise it goes back",
        rival: "the owner always has it back; or the later buyer always keeps it; or a convention, as #357 and #367 had it",
        tells: "an owner that was lied to about the very thing the buyer would have seen, had it asked",
        ..NONE
    },
    Decision {
        of: "384",
        weight: Convention,
        serves: &[],
        short: "Five things have an answer where nothing was said, and may be agreed otherwise",
        says: "Ten of the fifteen conventions count as answered, and the other five have an answer where nothing was said",
        rival: "they stay fifteen open choices, as the first test leaves them",
        tells: "two strangers that each could tell how the other reads a promise, and differ",
        ..NONE
    },
    Decision {
        of: "387",
        weight: Shapes,
        serves: &[Told],
        short: "A change is idle if uses of that kind were seen to go on across it",
        says: "A change to another's thing is idle if uses of that kind were seen to go on across it, unless the owner let it be seen that its own needs more",
        rival: "only what this very thing was seen to bear; or the owner's word",
        tells: "a delicate use that looks like any other, begun a moment ago, with no time to put up a notice",
        since: &[(563, "what has an owner is changed by its leave, whatever uses of the kind bear")],
        ..NONE
    },
    Decision {
        of: "392",
        weight: Shapes,
        serves: &[Own, Acts],
        short: "A use that was begun holds against what others do, and not only against what happens",
        says: r#""Let me finish" holds against what others do, and not only against what happens. What else would end a use is asked in #393, and only a wrongdoer's refusal is left for whoever denies this (#394)"#,
        rival: "a use ends when somebody puts its user out, though that is a wrong (present possession)",
        tells: "a wrong so old that nobody alive had a use of the thing before it",
        ..NONE
    },
    Decision {
        of: "396",
        weight: Telling,
        serves: &[Told],
        short: "The questions on conduct are worded so that they say what the table says",
        says: "The six questions on conduct are worded so that they come to the table in every case",
        rival: "the table is brought to the questions as they were; or the questions stay a rough guide",
        tells: "a case in which the words of a question and the code beside it mean two things",
        since: &[(523, "the sixth question asks who chose the last step as well"), (525, "the first question asks as well whether the act helps by itself"), (527, "nothing on conduct is decided beside the six any more")],
        ..NONE
    },
    Decision {
        of: "397",
        weight: Shapes,
        serves: &[Acts],
        short: "For a death the care is owed that the blow took, as after a maiming",
        ..NONE
    },
    Decision {
        of: "399",
        weight: Shapes,
        serves: &[Own, Told],
        short: "That care is owed until its victim would surely be gone, and nobody lets the killer off",
        says: "The care for a death is owed until its victim would surely be gone; and whoever took up a claim left to nobody can let it go, and not end it. *The first follows from what is owed for a kept tool, the second from #152 and #397 (#405)*",
        rival: "for as long as the victim would surely have lived, which is no time at all; or a friend of the killer may forgive for good",
        tells: "a robot that nothing wears out, whose killer pays for ever; several that take up one claim at once",
        ..NONE
    },
    Decision {
        of: "402",
        weight: Shapes,
        serves: &[Heard],
        short: "Being heard says what others may not do, and not what they have to provide",
        says: "*Confirmed by the author, 28 December 2026.* Being heard (R33) is read as #154 reads R18: no act of another's ends the way to object that one has, and nobody has to provide one. *Where every rule leaves somebody without, who that is follows from what each had a part in (#406)*",
        rival: "a rule leaves everybody a way, provided if need be: a community that keeps a room open (R18′)",
        tells: "somebody that nobody ever wronged, and that has nowhere to speak from",
        ..NONE
    },
    Decision {
        of: "405 (2)",
        weight: Shapes,
        serves: &[Told],
        short: "Where something only may have ended the use, the care goes on",
        says: "*Decided by the author, 28 December 2026.* Where something is seen that only may have ended the use, the care goes on",
        rival: "it ends there, since it isn't lost in every course (#115)",
        tells: "a ship on which nearly all were lost, and a killer that pays for one of the few",
        ..NONE
    },
    Decision {
        of: "405 (4)",
        weight: Shapes,
        serves: &[Own],
        short: "Whoever takes up a claim left to nobody has the rounds that it collected",
        says: "Whoever takes up a claim that was left to nobody has the rounds that it collected, and no more; what it hands back to the killer is still owed",
        rival: "it has the whole claim once it says so (#399 as first written)",
        tells: "somebody that went to great trouble to find the killer, and has the second round snatched away",
        ..NONE
    },
    Decision {
        of: "406 (4)",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "Where one of two goes without for good, it isn't one whose leave runs, nor one that the other's act brought to this",
        says: r#"*Confirmed by the author, 28 December 2026.* Where one of two has to go without for good and neither did wrong, it isn't the one that the other let in or lent to, nor one that would be left worse off for having come; otherwise the thing is its owner's. Read as a case of "nobody answers for what it had no part in" (R31). *What counts as a part, and that turns come first, is told in #407* *Amended by #409: also of a home that somebody got in good faith and gave up its own for*"#,
        rival: "the thing is its owner's in every case, which the first sentence of the small model lets stand; or whoever has it in hand keeps it",
        tells: "a borrower whose time was up and that had been told so, with a lender that is silent without its part",
        since: &[(454, "where neither had a part the clause is silent, and that the one who came stays is a decision"), (455, "one that gave up its own for the thing is no longer spared; title decides"), (550, "(4) only while the leave runs, or if the owner’s own act brought it to this")],
        ..NONE
    },
    Decision {
        of: "407",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "A borrower with no other voice keeps the part only while it has leave, or if its lender's act brought it to this",
        says: "One whose loan is over and that has no other voice keeps the part while its lender is silent; but not if it could have given it back in time, or hid that it couldn't, or had it from a lender that had no other. *All this only where the lender would lose something for good without the part.* Where the two can take turns, they do. *Amended by #408: only where neither can wait*. *Amended by #411: only what it saw or was told counts, and not what it could have found out*",
        rival: "it goes back in every case, as agreed; or it stays in every case (#406 as first explained)",
        tells: "a borrower that broke its own second part by being careless, a day before the time was up",
        since: &[(455, "also of a voice"), (545, "where both would die, what was hidden decides beside the last step"), (546, "(4) rests on a leave that had run out; the verdict stands by #406, as a decision"), (550, "(4) is given up: when the time is up the voice goes back, unless the lender’s act brought its holder to this")],
        ..NONE
    },
    Decision {
        of: "408",
        weight: Shapes,
        serves: &[Heard, Own],
        short: "A loan goes back when its time is up, unless its holder would lose something for good",
        says: "*Confirmed by the author, 29 December 2026.* A borrowed voice goes back when its time is up, and may be lent again if its owner likes. It stays only while its holder would lose something for good by giving it back. This narrows #292, and *goes also for an owner that only wants its spare back* (#343 (3)), *which Claude adopted, to be reviewed*",
        rival: "by turns, though the owner doesn't want it (#407); or it stays until another is at hand (#292, #343)",
        tells: "one that never had a voice of its own, and gives back the only one it will ever have, with nothing at stake just then",
        since: &[(550, "where neither can wait it goes back also if neither had a part")],
        ..NONE
    },
    Decision {
        of: "409",
        weight: Shapes,
        serves: &[Heard],
        short: "Whoever gave up its home in good faith for another isn't put out of that to die",
        says: "Whoever got a home in good faith and gave up its own for it isn't put out to die, though the owner has none either. It owes for its stay, and goes when it can live elsewhere. A case of #406 (4), which the author confirmed",
        rival: "the table of things as it stood: the owner has it",
        tells: "a buyer that could have asked who had lived there, and didn't",
        since: &[(455, "the owner has it if it would die too; whoever gave up its own goes")],
        ..NONE
    },
    Decision {
        of: "410",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "A guest whose leave is over may be put out, if its host would die otherwise and didn't bring it to this",
        says: "A guest whose leave is over, and that could have gone in time or hid that it couldn't, may be put out though it dies of it, if its host would surely die otherwise and it isn't enough to stop giving. One that couldn't go stays, though its host die. *Amended by #411: only what it saw or was told counts, and not what it could have found out*",
        rival: "no guest is ever put out where it can't live (#157, #341); or every guest whose leave is over, if its host would die",
        tells: "a guest that missed the last ship by being careless and not by choice *(answered since: #411)*",
        since: &[(550, "(1) is given up: a guest whose leave is over goes, whatever it could have done, unless its host brought it to this")],
        ..NONE
    },
    Decision {
        of: "411",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "Whoever was careless pays, and while its leave runs only one that saw it coming goes without",
        says: r#"A careless guest or borrower owes for what its staying costs, and isn't made to go without for good, *also if its host would die otherwise. One that saw it coming is, but only then.* Only what it saw or was told counts for that. Read from #291 *What "was told" means is in #412*. *That one that couldn't go owes for its host's death as well is withdrawn (#413)*"#,
        rival: "whoever could have found out answers for it in both ways (the letter of #407 and #410)",
        tells: "a guest that made a point of not asking when the last ship sails *(answered since: #412)*",
        since: &[(461, "of one that was let in or lent to"), (550, "one whose leave is over goes by title, careless or not; that carelessness by itself costs nobody its life stands")],
        ..NONE
    },
    Decision {
        of: "412",
        weight: Shapes,
        serves: &[Told],
        short: "One is taken to know what it was told, and what it is shown to have seen",
        says: "Somebody is taken to have known what it was told, whether it listened or not, and what it is shown to have seen. Whoever looked away and can't be shown to have is treated as careless: it stays, and owes",
        rival: "whoever saw that it might be so knew, shown or not; or only what it took in counts",
        tells: "two guests that each know that the other wasn't told",
        ..NONE
    },
    Decision {
        of: "413",
        weight: Shapes,
        serves: &[Acts],
        short: "A guest that couldn't go owes for its stay, and not for its host's death",
        says: "A guest that couldn't go owes for its stay and the air, and not for its host's death. A careless one, that could have, owes for that too",
        rival: "every innocent guest owes for the death as well (#411 (4)); or nobody owes for it but one that did wrong",
        tells: "somebody that bought a stolen home in good faith, and whose owner freezes outside *(answered since: #455)*",
        ..NONE
    },
    Decision {
        of: "414",
        weight: Shapes,
        serves: &[Acts],
        short: "For what a drone does owes whoever was its guardian then, or sent it",
        says: "For what a drone does owes whoever was its guardian at that time or had left it without one, and whoever sent it. Not whoever took it in later *While somebody holds it for a while, that one owes too if it could avert the harm (#419)*",
        rival: "whoever is its guardian when somebody asks (#289 as worded)",
        tells: "somebody that holds it for a while on a doubt, when it does harm *(answered since: #419, #427)*",
        ..NONE
    },
    Decision {
        of: "415",
        weight: Shapes,
        serves: &[Acts],
        short: "A keeper owes nothing to one that came to the danger, or for a wrong that it didn't see coming",
        says: "The three tables on who owes are read together: not for a danger that the harmed one came to, nor for another's wrong that a keeper didn't see coming, nor where nothing was lost",
        rival: "each table by itself",
        tells: "a keeper that saw a thief coming, whose victim knew of the thief as well",
        ..NONE
    },
    Decision {
        of: "416",
        weight: Shapes,
        serves: &[Own, Acts, Least],
        short: "Either of two may hold the other off a third's bread, and gains no bread by it",
        says: "Either of two may hold the other off a third's bread, and gains no bread by it. Whoever is in a third's room first may hold another off the goods it brought, and not off the room",
        rival: "neither may lay a hand on the other over a third's thing, but for its life (#249 as worded)",
        tells: "the goods could be moved, at some cost to the first",
        ..NONE
    },
    Decision {
        of: "417",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "A debtor's friend owes only while a claim on the gift has to wait for it",
        says: "A debtor's friend owes only while a claim on the gift has to wait for it. It owes nothing for a gift that was the giver's last, and where the thing can be had it answers with that *If it gives it on: #423*",
        rival: "it owes whenever it could tell (#370 as worded)",
        tells: "a friend that was given the last home, and knows that it was given so that nobody could reach it",
        ..NONE
    },
    Decision {
        of: "418",
        weight: Shapes,
        serves: &[Acts],
        short: "Whoever stopped a drone that had no guardian owes for that",
        says: "A drone that had to be stopped, and whose guardian is dead, is owed for that by whoever stopped it",
        rival: "nobody owes it anything (#188 as worded)",
        tells: "a drone that was sent by its guardian, which has died since",
        since: &[(461, "whoever is put out for its owner’s life may be left worse, and has that from whoever did the wrong")],
        ..NONE
    },
    Decision {
        of: "419",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "Whoever hands on a danger that it could tell of owes, unless the other knew",
        says: "Whoever hands on a danger that it could tell of owes, unless the other knew. Whoever holds another's drone for a while owes beside its guardian, if it could tell and avert the harm *If it was robbed of it: #420* *Through several hands: #421* *Not a guardian that was robbed: #422* *Nor one whose drone was taken out on a doubt: #427*",
        rival: "only who keeps it now owes, or its guardian (#289, #414 as worded)",
        tells: "the first says it in words that the other surely won't understand",
        since: &[(566, "nor is it freed by telling one that can’t stand for it")],
        ..NONE
    },
    Decision {
        of: "420",
        weight: Shapes,
        serves: &[Acts],
        short: "Whoever was robbed of a danger owes only for the harm that it would have done anyway",
        says: "Whoever was robbed of a dangerous thing owes for the harm if it had kept it so that it would have done harm anyway and could tell. If it was safe there, it owes nothing, though it saw what would happen and said nothing *Beside #422, for a drone: #430*",
        rival: "it never owes (#419 as worded); or whoever sees it coming owes a word",
        tells: "it was safe where it was but for one fault, and the thief came in by that",
        ..NONE
    },
    Decision {
        of: "421",
        weight: Shapes,
        serves: &[Acts],
        short: "Whoever could tell of a danger owes for it until somebody takes it on rightly and knows",
        says: "Whoever could tell of a danger, or stole it, owes for it until somebody takes it on rightly and knows of it. Whose it is doesn't matter for that *Of two dangers it is asked of the one that did the harm (#424)*",
        rival: "only the last two hands count (#419 as worded); or nobody that had it is ever let off",
        tells: "the one that knew took it on so as to destroy it, and didn't get to that",
        since: &[(566, "and, as far as others could tell, can stand for it")],
        ..NONE
    },
    Decision {
        of: "422",
        weight: Shapes,
        serves: &[Acts],
        short: "A guardian robbed of its drone without a fault of its own doesn't owe for it",
        says: "*Confirmed by the author:* a guardian that was robbed of its drone, without a fault of its own, doesn't owe for what it does meanwhile. *Claude's:* what counts as its fault is having sent, left or lent it, and not a door left open *And for what it could tell of and would have come anyway: #430*",
        rival: "it owes in any case, and has it back from the thief (#188 as worded)",
        tells: "the thief gives it away to somebody that can't tell",
        ..NONE
    },
    Decision {
        of: "423",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "Whoever was told of a claim and gives the house on in silence owes for the wait",
        says: "Whoever was told of a claim, and gives the house on in silence to somebody that has no other, owes for the wait. The new one stays",
        rival: "only whoever has it now owes (#417 as worded); or the new one is put out",
        tells: "the friend gives it on because the new one would die otherwise",
        ..NONE
    },
    Decision {
        of: "424",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "Of two dangers it is asked of the one that did the harm who could tell",
        says: "Where a thing has two dangers it is asked of the one that did the harm who could tell, who had a part, and who was told. If it took both, only whoever knew of both was told *Which one that is: #429*",
        rival: "to have told of any danger is enough (#421 as it may be read)",
        tells: r#"a warning so wide that it covers everything: "use at your own risk" *(answered since: #429)*"#,
        ..NONE
    },
    Decision {
        of: "425",
        weight: Shapes,
        serves: &[Own],
        short: "Turns are a rule for those that agreed on them",
        says: r#""You have had your turn" denies that letting go leaves a thing as it was, and needs a measure from outside. It is a rule for those that agreed on it"#,
        rival: "turns for all: whoever has waited longest goes next, and a turn is as long as somebody says",
        tells: "one uses a thing for a hundred years, and never needs all of it",
        since: &[(449, "there is a check for loops now")],
        ..NONE
    },
    Decision {
        of: "426",
        weight: Shapes,
        serves: &[Own],
        short: "Many have a part in a harm only if they stop a use that somebody had",
        says: "An act has a part in a harm that many make only if it stops, with some of the others, a use that somebody *had*. So the owners together owe nothing to one that finds all taken, and may not fence out one that has gone about there. *This narrows #297 (1), which the author confirmed*",
        rival: "each owner owes one that finds no place (the letter of #297); or only what is one's own counts",
        tells: "a herd that comes by once in ten years",
        ..NONE
    },
    Decision {
        of: "427",
        weight: Shapes,
        serves: &[Acts],
        short: "A guardian doesn't owe for its drone while others hold it on a doubt",
        says: "*Confirmed by the author:* a guardian doesn't owe for what its drone does while others lawfully hold it on a doubt. *Claude's:* unless its own wrong made the doubt, or it saw what would happen and said nothing",
        rival: "it owes in any case (#419 (3))",
        tells: "it says something, and isn't believed",
        ..NONE
    },
    Decision {
        of: "428",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "Whoever could tell what a helpless one needs answers until somebody takes it on and knows",
        says: "Whoever could tell what a helpless one needs, and handed it on in silence or left it, answers for that until somebody takes it on rightly and knows",
        rival: "only whoever has it now (#361 as worded)",
        tells: "it said so to somebody that forgets",
        since: &[(434, "one that was robbed answers only for what it would have neglected too, or could still have said"), (566, "and can care for it, as far as others could tell")],
        ..NONE
    },
    Decision {
        of: "429",
        weight: Shapes,
        serves: &[Told],
        short: "A warning frees if nothing was kept back that would have helped",
        says: r#"Whoever told is free if nothing that it kept back would have let the other avert the harm at less cost. "At your own risk" is enough only for one that can't tell more"#,
        rival: "any word is enough; or only the exact one",
        tells: "a warning so long that nobody finds the line that matters",
        since: &[(443, "a word frees towards one that comes later or takes the thing, and not towards one that was there first")],
        ..NONE
    },
    Decision {
        of: "430",
        weight: Shapes,
        serves: &[Acts],
        short: "Being robbed frees nobody of what its own neglect would have brought anyway",
        says: "A guardian that was robbed owes all the same for a harm that it could tell of, and that its own neglect would have brought without the theft",
        rival: "being robbed frees it of everything (#422 by its letter)",
        tells: "the thief is quicker than the neglect, and the harm comes a day sooner",
        since: &[(434, "to the drone itself one that was robbed also owes the word that would still help"), (572, "whoever plainly can’t stand for it frees nobody")],
        ..NONE
    },
    Decision {
        of: "431",
        weight: Shapes,
        serves: &[Acts],
        short: "To know of a danger isn't to agree to it",
        says: "Whoever knew of a danger bears the loss only if it agreed to it, or came when it was there already",
        rival: "knowing is enough (#361, #370 as worded); or only a word of agreement counts",
        tells: "one that was there first, stayed away for a year, and comes back",
        since: &[(574, "a trap on ground that nobody has shuts nothing")],
        ..NONE
    },
    Decision {
        of: "432",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "A guardian that was only careless gets its drone back",
        says: "A guardian that was only careless gets its drone back; for good it is kept from one that saw it, or was told and goes on",
        rival: "wherever a breach is sure (#190 as worded); or only if it saw it from the start",
        tells: "one that heeds every word and never looks by itself *(answered since: #443)*",
        since: &[(443, "a guardian that was told that it never looks, and goes on so, saw it")],
        ..NONE
    },
    Decision {
        of: "433",
        weight: Shapes,
        serves: &[Own, Told],
        short: "A thing passes only if its owner showed that it does",
        says: "A thing passes only if its owner showed that it does; what is unclear goes back",
        rival: "what was meant decides; or it passes unless it was clear that it doesn't",
        tells: "both have acted for years as if it had been a gift",
        since: &[(443, "if its giver destroyed what showed it, the doubt is its own")],
        ..NONE
    },
    Decision {
        of: "434",
        weight: Shapes,
        serves: &[Acts],
        short: "A robbed guardian owes its drone the word that would still help",
        says: "A guardian that was robbed owes its drone the word that would still help, and nothing that it can't do any more",
        rival: "it answers until somebody has it rightly and knows (#428 as worded); or it owes nothing more (#430, read of needs)",
        tells: "the word would reach the thief only at a great risk to the one that says it",
        ..NONE
    },
    Decision {
        of: "435",
        is: Replaced("441"),
        weight: Shapes,
        serves: &[Told],
        short: "One is a good if it has no feature that all shown to be unable lack",
        says: "One is a good only if it has no more than something that is shown to be unable to argue; *this narrows #168, which the author had confirmed*",
        rival: "a doubt counts only if somebody that looked so turned out to argue (#168, first half)",
        tells: "something added that stops one from arguing",
        since: &[(441, "by trying the known ways, and not by features: else whatever has whiskers is protected"), (444, "a difference counts whichever of the two has it, since some features hinder")],
        ..NONE
    },
    Decision {
        of: "436",
        weight: Shapes,
        serves: &[Least],
        short: "What stands idle and may be wanted again is open to one that can give it back",
        says: "What stands idle and may be wanted again is open only to one that can give it back",
        rival: "wherever nobody is using it (#352 as worded)",
        tells: "it gave up its own long before it found the house *(answered since: #442, #469)*",
        since: &[(442, "given up earlier counts the same, if it could tell what would be left to it"), (453, "asked of need itself as well"), (458, "also if it let its own fall down, and saw it"), (469, "also one that never had another home"), (563, "an idle thing isn’t open at all but by its owner’s leave")],
        ..NONE
    },
    Decision {
        of: "437",
        weight: Shapes,
        serves: &[Heard, Least],
        short: "A guardian may choose for its drone whatever nothing else surely beats",
        says: "The table on conduct lets a guardian choose for its drone whatever nothing else surely beats, as #187 has it",
        rival: "on a doubt only what costs nothing lasting (#181, read of guardians)",
        tells: "the guardian is the only one that has a doubt",
        ..NONE
    },
    Decision {
        of: "438",
        weight: Shapes,
        serves: &[Least],
        short: "What its owner surely will make no use of is open to whoever comes",
        says: "What its owner surely will make no use of is open, to whoever comes; to keep it from others is no use",
        rival: "title to the letter; or open to whoever is in want, if it surely isn't needed (#395)",
        tells: "one that says each year that it may sell it, and never does *(answered since: #438 (3), #475)*",
        since: &[(476, "some uses can’t count and others not but by who would be in want, which is need itself"), (563, "nobody can tell that of an owner that is there to begin one")],
        ..NONE
    },
    Decision {
        of: "439",
        weight: Shapes,
        serves: &[Acts],
        short: "Whoever took a thing owes what it surely cost to find it",
        says: "Whoever took a thing owes what finding it surely cost, whether or not it refused; *this narrows #289 and #291, which the author had decided*",
        rival: "only once it refused (#291 as worded); or both in any case",
        tells: "the search cost a hundred times what the thing is worth *(answered since: #446)*",
        since: &[(446, "however little the thing is worth"), (447, "with several, each owes the legs in which it had a part")],
        ..NONE
    },
    Decision {
        of: "440",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "Whoever comes to a danger bears what it would have been told had it asked",
        says: "Whoever comes to a danger bears what it would have been told had it asked, unless its keeper saw it and said nothing",
        rival: "only what it saw (#361, #370 as worded); or whatever it could tell",
        tells: "the keeper believed that everybody knew *(answered since: #445)*",
        since: &[(445, "that the keeper thought they knew does not free it")],
        ..NONE
    },
    Decision {
        of: "441",
        weight: Shapes,
        serves: &[Told],
        short: "That one can't argue is shown by trying every known way",
        says: "It is shown that one can't argue once every known way of arguing was tried on it, or on others alike; *it mends #435, and brings back a part of #168*",
        rival: "no feature that everybody shown to be unable lacks (#435); or nobody that looked so argued (#168, first half)",
        tells: "a way is known, and nobody can afford to try it",
        since: &[(444, r#""alike" is: in all but what is known to make no difference"#), (600, "only where nobody has seen what becomes of its like; an animal is a good that moves")],
        ..NONE
    },
    Decision {
        of: "442",
        weight: Shapes,
        serves: &[Acts],
        short: "Whoever gave up its home, and could tell that only others' would be left, is kept out",
        says: "Whoever gave up its home, and could tell that only others' would be left to it, is kept out as if it had done so for this house",
        rival: "only if it gave it up for this very house (#436 as worded); or whoever stands there may come in",
        tells: "it could tell, and was a day short of paying for another *(answered since: #469)*",
        since: &[(458, "also if it saw its home fall down and could have stopped it; and careless isn’t enough to keep it out"), (469, "at the door of an idle room it isn’t asked any more how the home was lost"), (563, "an idle room isn’t open to the other either")],
        ..NONE
    },
    Decision {
        of: "443",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "A guardian that was told that it never looks saw it",
        says: "A guardian that was told that it never looks, and goes on so, counts as one that saw it; a warning frees towards those that come later",
        rival: "it keeps its drone as long as it heeds each single word (#432 as worded); a warning frees towards everybody (#429 as worded)",
        tells: "it looks now and then",
        ..NONE
    },
    Decision {
        of: "444",
        weight: Shapes,
        serves: &[Told],
        short: "A trial counts for another if they are alike in all but what is known to make no difference",
        says: "A trial on one counts for another only if they are alike in all but what is known to make no difference; *it mends #435 and #441*",
        rival: "it has nothing that the tried one lacks (#435); or no difference between them was ever shown to matter",
        tells: "two features that each make no difference, and together do",
        ..NONE
    },
    Decision {
        of: "445",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "That a keeper believed that all knew doesn't free it",
        says: "A keeper that saw the danger owes each that it didn't reach, though it believed that all knew",
        rival: "free if it believed so; or once it told one of them",
        tells: "it was told by the other that it knew",
        ..NONE
    },
    Decision {
        of: "446",
        weight: Shapes,
        serves: &[Acts],
        short: "The search for a stolen thing is owed in full by the cheapest way, however dear",
        says: "The search for a stolen thing is owed in full by the cheapest way, though it cost a hundred times what the thing is worth",
        rival: "up to what the thing is worth; or nothing where it costs more",
        tells: "the owner searches in order to ruin the thief",
        ..NONE
    },
    Decision {
        of: "447",
        weight: Shapes,
        serves: &[Acts],
        short: "Each of several thieves owes the whole of what it had a part in",
        says: "Of several thieves each owes the whole of every leg of the search in which it had a part, paid once",
        rival: "equal shares; or what would have been spared without it alone (#115)",
        tells: "the first gave the thing back to the second",
        ..NONE
    },
    Decision {
        of: "448",
        weight: Telling,
        serves: &[Heard],
        short: "That being put out ends no use is no premise where P1 says it already",
        says: "That being put out doesn't end a use is no condition any more for what one can't surely spare, as P1 says it; for the rest present possession has to let a passer-by end a use too",
        rival: "a use ends by a wrong alone, and one that denies liability may hold that (#394)",
        tells: "two that can't be heard without the thing, neither of which did a wrong *(answered since: #455)*",
        since: &[(449, "of the four rules only title comes to rest and lets no wrong take the place of its victim"), (450, "of the four rules title alone comes to rest, and P3 has that already"), (454, "where neither had a part two rules are left and ours is a decision")],
        ..NONE
    },
    Decision {
        of: "449",
        weight: Telling,
        serves: &[Own],
        short: "That a rule comes to rest is what a critic may be asked to grant, and no premise",
        says: "That a rule has to come to rest is named as a condition a critic may be asked to grant, and isn't added to the premises; a loop by agreement is no fault",
        rival: "make it a premise (then of what can be spared only title and need are left); or call every loop a fault",
        tells: "a rule that comes to rest only after very many rounds",
        since: &[(450, "it follows from P3, and asks for less than P3"), (452, "need goes round once wants change")],
        ..NONE
    },
    Decision {
        of: "450",
        weight: Telling,
        serves: &[Own],
        short: "That a rule comes to rest is told as following from P3",
        says: "That a rule comes to rest is no premise: it follows from P3. It is named as what can be asked of whoever refuses P3",
        rival: "put it in the place of P3, and leave need standing beside title for what can surely be spared",
        tells: "somebody whose want comes and goes, so that need itself goes round *(answered since: #452)*",
        since: &[(452, "need comes to rest only while nobody changes in want"), (457, "and without P2 there is one kind of rival more"), (493, "the last step against need follows if whether a loss counts turns only on the one that loses")],
        ..NONE
    },
    Decision {
        of: "451",
        weight: Telling,
        serves: &[Least],
        short: "What isn't forbidden isn't ranked",
        says: "What isn't forbidden is one's own choice, a convention, or a place left open; between two that haven't agreed an open place isn't called a convention; what is permitted isn't ranked",
        rival: "rank permitted acts by how wise they are; or call title and need two conventions",
        tells: "one that joins a commons under title and then its owner dies",
        ..NONE
    },
    Decision {
        of: "452",
        weight: Telling,
        serves: &[Own],
        short: "P3 stays as it is worded",
        says: "P3 stays as it is worded, though 'comes to rest whatever happens' says the same if P2 is granted",
        rival: "put that in the place of P3, since it names no owner and no use",
        tells: "a want that one brings on oneself, by a rule that asks how it came about *(answered since: #453)*",
        since: &[(453, "if a want that one made oneself counts the robots alone can keep it going"), (457, "the 480 come down to one kind: once, and never again")],
        ..NONE
    },
    Decision {
        of: "453",
        weight: Telling,
        serves: &[Told],
        short: "That want of one's own making counts for nothing is told against need, and changes no rule",
        says: "Nothing changes in our rules; it is told against need that what one can spare is whoever's that burns its own, unless others can tell how a want came about",
        rival: "need, unless of one's own making, with a record of who lost what and how",
        tells: "somebody that let its bread rot, and didn't burn it *(answered since: #458)*",
        since: &[(458, "the same of bread one lets rot")],
        ..NONE
    },
    Decision {
        of: "454",
        is: Replaced("455"),
        weight: Shapes,
        serves: &[Heard],
        short: "Whoever came in good faith and gave up its own stays, where neither had a part",
        says: "Where neither had a part in it, whoever came in good faith and gave up its own for the thing stays, as decided in #345 (1) and #409; it is named as a decision, and no longer as following from P1",
        rival: "its owner has it back, as the one that was first",
        tells: "the thief is found after all, or another home a day later",
        since: &[(455, "one answer is left, the first owner’s, once title is asked as well")],
        ..NONE
    },
    Decision {
        of: "455",
        weight: Shapes,
        serves: &[Own, Acts],
        short: "Where neither had a part and one goes without, the thing is its first owner's",
        says: "*Decided by the author, 29 December 2026:* where a thief sold a thing on, the first owner has it, and the later victims have their claims against the thief. *Adopted by Claude:* the same where no thief had a hand in it, if both would lose something for good and neither had a part",
        rival: "whoever came in good faith and gave up its own stays (#409, #454)",
        tells: "one that was swept into a room by a wave, after it had left its own to save another",
        since: &[(462, "not if its owner’s own act, with the other living there, left it no other")],
        ..NONE
    },
    Decision {
        of: "456",
        weight: Shapes,
        serves: &[Acts],
        short: "Whoever destroyed another's only home gives up its own last one, if one of the two goes without",
        says: "Whoever destroyed the only home that another can live in gives up its own last home to that one, if one of the two has to go without, and so does whoever was given it after the wrong",
        rival: "it keeps the place it lives in, as to put it out takes a hand on its body (#339)",
        tells: "one that burnt the home by a mistake that nobody could have seen",
        since: &[(459, "also if it sold its home after the wrong, and the price gets no other"), (461, "also by mistake, *confirmed by the author*")],
        ..NONE
    },
    Decision {
        of: "457",
        weight: Telling,
        serves: &[Same],
        short: "\"Once, and never again\" is told as a rival that costs P2, and not as refuted",
        says: "'It may be taken once, and never again' is told as a rival that costs P2 and needs a number, and not as refuted",
        rival: "a new division, one time for all, that gives a ground for the one time",
        tells: "a thing that nobody began to use, and that several were given at once",
        ..NONE
    },
    Decision {
        of: "458",
        weight: Shapes,
        serves: &[Acts],
        short: "One's own doing is what one did, and what one saw coming and could have stopped",
        says: "One's own doing is what one did, and what one saw coming and could have stopped; whoever was only careless may come into an idle home, and owes for its stay",
        rival: "only deeds count; or carelessness counts too (#442 as worded, by #290)",
        tells: "a roof that could have been mended at a price that nobody would have paid *(answered since: #458 (6))*",
        since: &[(469, "at the door of an idle room it isn’t asked any more; whoever was careless is kept out too")],
        ..NONE
    },
    Decision {
        of: "459",
        weight: Shapes,
        serves: &[Acts],
        short: "What was sold after a wrong is still had by one that is lost by it otherwise",
        says: "What was sold after a wrong may still be had by one that is lost by that wrong otherwise, if the price is of no use to it; for any other debt it is the buyer's, also if it knew",
        rival: "what the buyer could tell decides (#379); or a claim never goes along with a sale",
        tells: "a buyer that is itself lost without the thing, and has begun to use it *(answered since: #463)*",
        since: &[(463, "also against a buyer that would be lost by it, unless it bought before the wrong or went by what the claimant let be seen")],
        ..NONE
    },
    Decision {
        of: "460",
        weight: Shapes,
        serves: &[Acts],
        short: "What was snatched gives nobody the say over a drone",
        says: "Of two that may be a drone's guardian, what can be undone is up to whoever had it in hand last without having snatched it",
        rival: "whoever has it in hand, however it came by it (#351 as worded); whoever had it first of all",
        tells: "one that snatched it back, and is shown later to be its guardian",
        ..NONE
    },
    Decision {
        of: "461",
        weight: Shapes,
        serves: &[Acts],
        short: "A mistake doesn't spare its doer where one of two goes without",
        says: "*Confirmed by the author, 29 December 2026:* one that burnt another's only home by a mistake gives up its own last one. *Claude's:* why that doesn't clash with #411: only where the other had let it in is it asked what the doer chose",
        rival: "whoever chose nothing keeps what it has (#411, read of everybody)",
        tells: "two that brought it about together, each by a mistake *(answered since: #464)*",
        since: &[(462, "a guest that did it by mistake goes; one that only didn’t see it coming stays"), (464, "of several that did it together any may be asked, and one that didn’t mean it may ask on of one that did"), (480, "the same of a life")],
        ..NONE
    },
    Decision {
        of: "462",
        weight: Shapes,
        serves: &[Acts],
        short: "Where one place is left, whoever's own act left it so goes, the owner too",
        says: "Where one place is left for two, that one goes whose own act, with both living there, left one of two, the owner included, and whatever it knew. A wrong comes before that, and leave and title after. *A guest that did it by mistake goes as well*",
        rival: "the owner has it however it lost its other home (#455 as worded); only what was meant counts",
        tells: "a use that ends slowly, so that nobody can say which act ended it *(answered since: #468)*",
        since: &[(468, "of a home that went bit by bit, whoever took so many bits that it would stand without them had a part"), (471, "one that came in adrift by its own act did a wrong by it, if the owner might need the room"), (473, "if its owner ended the other place by choice, the owner goes, also where the other is there by a wrong")],
        ..NONE
    },
    Decision {
        of: "463",
        weight: Shapes,
        serves: &[Acts],
        short: "The oldest claim on a wrongdoer's home holds against its buyer too",
        says: "Whoever's only home was burnt has the burner's home also against a good-faith buyer that would die without it, and against a later victim that got there first; not if the buyer bought before, or the claimant saw the sale and let it go by",
        rival: "whoever has begun goes on (#382 (5), read of this too), the buyer as well",
        tells: "two victims of one fire, and which of them is told first *(answered since: #467)*",
        since: &[(502, "not one that bought before and saw what was coming")],
        ..NONE
    },
    Decision {
        of: "464",
        weight: Shapes,
        serves: &[Acts],
        short: "Whoever lost its home by several may ask any of them",
        says: "Whoever lost its only home by what several did together may ask any one of them for its last; whoever didn't mean it may ask on of one that did. One that had a part itself may ask only one that meant it",
        rival: "a lot among them; each bears a share, so that nobody gives up a home",
        tells: "shares of a thing that can't be split",
        since: &[(498, "one that chose the last step itself may ask nobody"), (500, "where one burnt the last on purpose, and could tell, that one goes")],
        ..NONE
    },
    Decision {
        of: "465",
        weight: Shapes,
        serves: &[Least],
        short: "An idle room isn't barred, whichever way one reads that a norm must be findable",
        says: "Nothing hangs on which reading of R38 is taken but whether to break into an idle room is a wrong, and whether its owner may bar the way. *Ours stays*",
        rival: "the plain reading, with a bound at rooms in use",
        tells: "how far a shut room may be from being needed and still count as in use *(answered since: #475)*",
        since: &[(466, "an owner may not bar the way to an idle room unless something is spoiled"), (469, "the two readings part at an open door as well, if the owner may come back"), (554, "R38 is no premise any more, so nothing of ours hangs on its reading")],
        ..NONE
    },
    Decision {
        of: "466",
        weight: Shapes,
        serves: &[Least],
        short: "An owner bars somebody only where its use would be stopped or something spoiled",
        says: "An owner may keep somebody out of a room only if its use would surely be stopped or something spoiled, whatever it says and however much the other wants it. Read off the table on conduct",
        rival: "its word is enough (title to the letter)",
        tells: "how small a thing that is spoiled may be and still count *(answered since: #470)*",
        since: &[(469, "that one couldn’t go again counts as a loss, where the owner may need the room"), (470, "how small a thing may be and still count has no answer of its own: any loss counts"), (563, "an owner’s no needs no reason")],
        ..NONE
    },
    Decision {
        of: "467",
        weight: Shapes,
        serves: &[Own, Same],
        short: "Of two victims of one wrong, whoever is in stays",
        says: "Of two victims of one wrong and one home, whoever is in stays, though the wrongdoer favoured it",
        rival: "a lot, also after one of them is in; whoever was favoured gives way",
        tells: "a home that both can live in by turns *(answered since: #408: whoever can take turns loses nothing for good)*",
        ..NONE
    },
    Decision {
        of: "468",
        weight: Shapes,
        serves: &[Acts],
        short: "A home that wore away was ended by whoever took enough that it would stand without that",
        says: "A home that wore away counts as ended by whoever took so many bits that it would stand now without them; what living there wears off is nobody's",
        rival: "whoever took the last bit, or the most",
        tells: "bits that can't be told apart by who took them",
        ..NONE
    },
    Decision {
        of: "469",
        weight: Shapes,
        serves: &[Own, Least],
        short: "One that couldn't go again may not come into a room that its owner may need",
        says: "One that couldn't go again, since it would die outside, may not come into an idle room whose owner may need it, though it had no part in its want. Inside it isn't put out to die, and owes from the first day. **Reverses #342 (3)**",
        rival: "it may come in unless it gave up its own home (#342, #436); or it may come in, and be put out to die (#246, before #341)",
        tells: "a ship that is likely to come, and not surely *(answered since: #475)*",
        since: &[(471, "one that a wave threw in, or that is owed a place, does no wrong by being there"), (472, "also if somebody has promised it a seat, one for each that is inside"), (475, "“surely” is told by days: it has to be gone by the first on which the owner may come"), (563, "nor may one that could go again")],
        ..NONE
    },
    Decision {
        of: "470",
        weight: Shapes,
        serves: &[Same, Own],
        short: "A loss counts however small",
        says: "However small, a loss counts: an owner may keep a lock whole, though one dies for it at the door",
        rival: "it has to bear each small loss; or small losses up to a sum; or any that is less than what the other would lose, which is need",
        tells: "a lock whose owner would never miss it, and that the other could pay for at once *(answered since: #470 (6))*",
        ..NONE
    },
    Decision {
        of: "471",
        weight: Shapes,
        serves: &[Acts],
        short: "One that came by its own act goes, where the owner lost its other home later and not by choice",
        says: "One that came by its own act into an idle room that its owner might need goes where one of the two has to, though the owner burnt its other home later",
        rival: "the owner goes, as its act left one place of two (#462 as worded)",
        tells: "an owner that burns its second home so that the other has to go *(answered since: #473)*",
        since: &[(473, "not where the owner chose to end its other home: then the owner goes")],
        ..NONE
    },
    Decision {
        of: "472",
        weight: Shapes,
        serves: &[Least],
        short: "A seat for each makes one adrift able to go again, so an idle room is open to it",
        says: "Somebody's promise of a seat makes one adrift able to go again, so it may use an idle room; one seat for each, and the promise holds while somebody is inside on it",
        rival: "one that would die outside is kept out whatever others promise; or one seat is enough for all",
        tells: "a promise by somebody that may die or fail before the owner comes *(answered since: #474)*",
        since: &[(474, "a word isn’t enough, the seat has to be given now"), (563, "no seat opens an idle room any more; what a seat is stays so")],
        ..NONE
    },
    Decision {
        of: "473",
        weight: Shapes,
        serves: &[Acts],
        short: "An owner that chose to end its other home goes itself",
        says: "An owner that chose to end its other home goes, though the one in its first came in by a wrong; for a slip or a storm it is the other that goes. **Reverses #471 for that case, and #462 (5)**",
        rival: "the wrong is asked first, whatever the owner chose (#462, #471)",
        tells: "an owner that sells its second home as it needs the money to live",
        since: &[(498, "of two that each chose, the one that chose the last step")],
        ..NONE
    },
    Decision {
        of: "474",
        weight: Shapes,
        serves: &[Told, Least],
        short: "Only a seat that was given now counts",
        says: "Only a seat that was given now opens an idle room to one adrift, and not a promise; that it may burn doesn't count",
        rival: "a promise is enough (#472 as worded); or nothing is, as everything may burn",
        tells: "a promise with a pledge laid down for it",
        since: &[(563, "nor does a seat that was given open it")],
        ..NONE
    },
    Decision {
        of: "475",
        weight: Shapes,
        serves: &[Told],
        short: "That an owner is long gone or silent doesn't make it sure that it won't come",
        says: "That an owner has long been gone, or is silent when asked, doesn't make it sure that it won't need its room; that it can't be back before a day does, till then",
        rival: "so many years are enough; or silence when asked",
        tells: "an owner that was asked again and again for years, and surely heard it each time",
        ..NONE
    },
    Decision {
        of: "476",
        weight: Shapes,
        serves: &[Same, Own],
        short: "To sell or give a thing is a use as much as to eat it",
        says: "To sell or give a thing counts as a use as much as to eat it; an offer that stands to whoever comes binds its owner while it stands",
        rival: "to eat goes before to sell; or what counts is who would be in want, which is need",
        tells: "a shop open to all whose owner turns away one that is starving",
        ..NONE
    },
    Decision {
        of: "477",
        weight: Shapes,
        serves: &[Own, Acts],
        short: "To pay for a wrong is no leave to do it",
        says: "Whoever says that it will do a wrong again and pay for it has made a threat, and may be met as one while it stands",
        rival: "it may be stopped only while it is at it; or whoever pays may",
        tells: "one that has done it every week for a year and never says a word",
        since: &[(481, "where it says “whoever pays may”, others may do the like to it at that price, while it stands by that")],
        ..NONE
    },
    Decision {
        of: "478",
        weight: Shapes,
        serves: &[Acts],
        short: "One threatened into a wrong owes what the one that threatened can't pay",
        says: "One that was threatened into a wrong owes its victim what the one that threatened can't pay, and has it back from that one. Two that are alike in it share it alike",
        rival: "it is excused (#25 with R10)",
        tells: "one that was made to break what was its victim's only home",
        ..NONE
    },
    Decision {
        of: "479",
        weight: Shapes,
        serves: &[Own],
        short: "A loan for a set time ends on its day, and not before",
        says: "A lender that named a day has its thing back from that day on, and not before",
        rival: "whenever it asks (#82 as worded); or once the borrower is done",
        tells: "a lender that named a day when it couldn't foresee what it needs the thing for now",
        ..NONE
    },
    Decision {
        of: "480",
        weight: Shapes,
        serves: &[Acts],
        short: "Whoever is about to kill by its own act may be stopped, by mistake or not",
        says: "One that is about to kill by an honest mistake, or since it was threatened, may be killed if nothing less stops it. *#163, which the author decided, is read as speaking only of those that do nothing themselves*",
        rival: "only one that means it may be killed",
        tells: "one that was lied to so well that everybody would have made its mistake",
        ..NONE
    },
    Decision {
        of: "481",
        weight: Shapes,
        serves: &[Same],
        short: "Whoever says that one may do a wrong and pay gives that leave against itself",
        says: "Whoever says that one may do a wrong if one pays has given leave for the like to itself, at that price, until it takes that back; a wrong alone gives none. *That nothing here punishes is the author's word*",
        rival: "the like may never be done; or whenever somebody did a wrong, also afterwards (estoppel)",
        tells: r#"one that says "whoever pays may", and has nothing that anybody would want to use"#,
        ..NONE
    },
    Decision {
        of: "482",
        weight: Telling,
        serves: &[Acts],
        short: "That the doer bears the doubt is told as following, and not as a premise",
        says: "The doubt that a wrong made falls on its doer by sentences 5 and 8, and R15 isn't counted as a premise of its own any more; it stays in the list",
        rival: "it stays a premise (#179)",
        tells: "two wrongs, one of each side, that made one doubt between them",
        ..NONE
    },
    Decision {
        of: "483",
        weight: Shapes,
        serves: &[Heard, Same],
        short: "Neither of two in one body is cut away to save the other",
        says: "Twins in one body decide by turns what can be undone, and together what can't. To cut them apart, where one dies of it that could still argue, isn't permitted, though both may die otherwise",
        rival: "the one that could live is saved (numbers, or whose the heart is); or nothing is done without both",
        tells: "twins of whom one always sleeps when it is its turn",
        ..NONE
    },
    Decision {
        of: "484",
        weight: Shapes,
        serves: &[Own, Acts],
        short: "A creditor uses its debtor's thing until the debt is made up, and doesn't sell it",
        says: "A creditor uses its debtor's only spare thing until the debt is made up, and gives it back; what is used up in one go waits for the debtor to pay",
        rival: "it may be sold against its owner's will, and the difference handed over",
        tells: "a ship that earns so little that the debt outlasts it",
        ..NONE
    },
    Decision {
        of: "485",
        weight: Telling,
        serves: &[Heard, Told],
        short: "To have found a rule right is to have left others a way to show that it is wrong",
        says: "To have found a rule right asks that one would have said otherwise had it been wrong, as far as the rule itself could hide that; so whoever claims it grants P1",
        rival: "one may have found something though one would have said so in any case; or a claim to be right is only a guess",
        tells: "a claimant that hears a fair sample and silences the rest",
        since: &[(493, "P1 speaks of rules that are to bind whoever refuses them"), (539, "whoever wants to find out whether its rule is right grants it as well")],
        ..NONE
    },
    Decision {
        of: "486",
        weight: Shapes,
        serves: &[Same],
        short: "What tells for an act tells against stopping it, by one rule",
        says: "What tells for an act counts as telling against stopping it, and one rule judges both",
        rival: "something may tell for an act though nobody would lose by its being stopped",
        tells: "a rule for the sake of a beauty that nobody will ever see",
        ..NONE
    },
    Decision {
        of: "487",
        weight: Telling,
        serves: &[Same],
        short: "That a verdict doesn't turn on who argues isn't granted with being heard",
        says: "That a rule is found and not made says nothing of whether its verdicts turn on who argues; so P4 isn't granted with P1",
        rival: "whoever grants that right is found has granted title to the silent too",
        tells: "somebody asleep beside its boat, and a passer-by who says whose it is",
        since: &[(516, "it is a clause of P2, if who argues isn't named among what tells against an act"), (521, "whoever refuses it lives with things that go to and fro, as with criticism 3, or comes to the rule on idle things")],
        ..NONE
    },
    Decision {
        of: "488",
        weight: Shapes,
        serves: &[Told],
        short: "Whoever takes because it loses more has to be sure of it",
        says: "Whoever takes because it loses more has to be sure of it, so weighing reaches only what its holder surely needs less",
        rival: "whoever is likely to lose less gives way, as others can follow that too",
        tells: "medicine that will most likely never be needed by its owner, and a stranger losing an eye",
        since: &[(492, "others that might be given the thing count as well; the ground in doubt is being sure, and P3 only for what can surely be spared"), (573, "where a life may hang on it, to act unsure goes against P1")],
        ..NONE
    },
    Decision {
        of: "489",
        weight: Shapes,
        serves: &[Own, Told],
        short: "Walking off isn't letting go, but for whoever knew that it is taken so",
        says: "Walking off isn't letting go, but for whoever knew that it is taken so; what one can't be heard without isn't lost by it in any case",
        rival: "whoever walks off has let go, whether it knew or not",
        tells: "a traveller that leaves its cup on a table in a country whose custom it doesn't know",
        ..NONE
    },
    Decision {
        of: "490",
        weight: Shapes,
        serves: &[Own],
        short: "Letting go leaves a thing as it was before one had it",
        says: "Letting go leaves a thing as it was before one *had* it, and not as before one's last use of it",
        rival: "it leaves it as before the last use, so that what one used twice stays one's own",
        tells: "two that share a thing by turns, and one of them leaves",
        since: &[(491, "the same was asked of the other theorems"), (516, "nor is it needed that arguing makes no difference, as that is said in P2 already")],
        ..NONE
    },
    Decision {
        of: "491",
        weight: Telling,
        serves: &[Same],
        short: "A set of demands comes with something that meets it",
        says: "A set of demands comes in only with something that meets it",
        rival: "to take each theorem as it is, since Lean accepts it",
        tells: "a theorem whose premises are written out and clash",
        since: &[(494, "a second clash was found among those it had left")],
        ..NONE
    },
    Decision {
        of: "492",
        weight: Shapes,
        serves: &[Same],
        short: "If need counts, it counts of everybody who might be given the thing",
        says: "Need counts of everybody who might be given the thing, and not only of the two that dispute it",
        rival: "only those count who are here and ask",
        tells: "one pill, its healthy owner, a stranger losing an eye, and a town where somebody may fall ill",
        ..NONE
    },
    Decision {
        of: "493",
        weight: Shapes,
        serves: &[Own],
        short: "Consent is asked of acts, and not of rules",
        says: "Whether one needs another's consent doesn't turn on what oneself would lose; it is given as the ground of P3, and P3 stays the premise",
        rival: "the principle said of rules, by which no title binds one that refuses it; or said in P3's place",
        tells: "an act against somebody that nobody would call wrong though it was refused",
        since: &[(495, "said of a use that is itself against nobody, or it forbids defence")],
        ..NONE
    },
    Decision {
        of: "494",
        weight: Shapes,
        serves: &[Told],
        short: "A sign that could be given with the weapon still there ends no hold",
        says: "Others go by what they see and not by the conduct itself, so a sign that could be given with the weapon still there ends no hold",
        rival: "that it did put a weapon down is known, and is enough",
        tells: "one that did all it could, and is held since somebody else might have looked the same",
        ..NONE
    },
    Decision {
        of: "495",
        weight: Shapes,
        serves: &[Own],
        short: "One can refuse only for a use that is itself against nobody",
        says: "One can refuse only for a use that is itself against nobody; one that can't be asked is measured by being let alone",
        rival: "consent asked for whatever ends a use, by which nobody may stop a robber",
        tells: "an act that is refused, ends a use against nobody, and that nobody would call wrong",
        since: &[(496, "counted for each use of each thing, from when that use began")],
        ..NONE
    },
    Decision {
        of: "496",
        weight: Shapes,
        serves: &[Own, Told],
        short: "An act has begun, for whoever it touches, when it begins to use what they use",
        says: "An act has begun, for whoever it touches, when it begins to use the thing they use, and not when its doer set out",
        rival: "counted from the start of the whole undertaking, by which a walker may tread on whoever sat down later",
        tells: "an undertaking that can't be cut into uses of things",
        ..NONE
    },
    Decision {
        of: "497",
        weight: Telling,
        serves: &[Own],
        short: "The step from may to must keep off is put on two things that name no duty",
        says: "The step from a liberty to a claim on goods is put on two things that name no duty: refusals aren't weighed, and taking comes to rest",
        rival: "the claim is a premise by itself (R19)",
        tells: "a rule that asks consent, comes to rest, and by which some use may be taken",
        since: &[(520, "without asking for consent the other priorities leave two rules, which part on one case")],
        ..NONE
    },
    Decision {
        of: "498",
        weight: Shapes,
        serves: &[Acts],
        short: "Of two that each chose a part, the one goes that chose the last step",
        says: "*Confirmed by the author, 31 December 2026.* Of two that each chose a part in it that one home is left, the one goes that chose the step that left too little, also if the other had wronged it",
        rival: "whoever meant a wrong goes; the wrong is asked first",
        tells: "a wrongdoer that burns all but one of somebody's homes, and waits",
        since: &[(523, "the six questions ask it now, and come to the same in all 910 histories"), (545, "a silence that lets the other take the step counts as the step")],
        ..NONE
    },
    Decision {
        of: "499",
        weight: Shapes,
        serves: &[Heard, Acts],
        short: "Leave to destroy is leave, a warning frees no thief, and a deal puts nobody out to die",
        says: "Three answers that nobody had written down: who destroyed a home with leave keeps its own; a thief that announced itself owes; who sold its only home isn't put out to die unless the buyer would die too",
        rival: "a deal is a deal; to be told is to bear the risk",
        tells: "a seller that sells its only home again and again",
        ..NONE
    },
    Decision {
        of: "500",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "Of several that burnt a home each, whoever knowingly burnt the last goes",
        says: "Of several that burnt one home each of the same robot, the one goes that burnt the last on purpose and could tell that it was; else any of them may be asked. *The author agreed to this mend, 30 December 2026*",
        rival: "whoever burnt the last on purpose goes, whether or not it could tell",
        tells: "one that takes care not to know how many are left",
        since: &[(502, "if that one has a home; and whoever saw the last fire coming counts as having lit it")],
        ..NONE
    },
    Decision {
        of: "501",
        weight: Shapes,
        serves: &[Heard],
        short: "Five things can't be handed on without its being another that argues",
        says: "Five things can't be handed on without its being another that argues: to understand, to hold two things together, to settle, to govern one's hands, to keep one's secret",
        rival: "any of them can, if the helper is honest; or a secret is what makes one who one is",
        tells: "a helper that somebody trusts for good reasons, and that explains to it what everything means",
        since: &[(529, "a seal has to name the occasion as well, or an old message passes for a new one")],
        ..NONE
    },
    Decision {
        of: "502",
        weight: Shapes,
        serves: &[Acts],
        short: "If whoever answers first has nothing to give, the next is asked",
        says: "If whoever burnt somebody's last home has none to give, whoever burnt an earlier one goes; one that saw the last fire coming when it lit the first may be asked like the last; and one that bought the burner's home before, and saw what was coming, doesn't keep it",
        rival: "the last one goes or nobody; bought before is bought",
        tells: "one that sees it coming, and lights the first fire to warn the other off",
        ..NONE
    },
    Decision {
        of: "503",
        weight: Telling,
        serves: &[Same],
        short: "That a word counts for one side only is told as a reason against need, and not as a refutation",
        says: "That whoever weighs lets a word count for one side only is told as a reason against it, and not as a refutation",
        rival: "it refutes need, since a sale couldn't hold",
        tells: "a rule by which a claim to help can't be dropped, and that says so of every claim",
        ..NONE
    },
    Decision {
        of: "504",
        weight: Telling,
        serves: &[Same],
        short: "A new case is put to ten questions before anything is decided for it",
        says: "New cases are put to ten questions in order, before anything is decided for them",
        rival: "each case by itself; or a ranking of what matters more",
        tells: "a case that the ten settle, and that everybody finds wrong",
        since: &[(524, "the seventh question asks whether that one can as well; nine decisions say otherwise in 13 scenarios")],
        ..NONE
    },
    Decision {
        of: "505",
        weight: Telling,
        serves: &[Same],
        short: "A premise that follows from others gets no function of its own",
        says: "A premise that follows from others gets no function of its own",
        rival: "a function for each, so that a rival can be tried in one line",
        tells: "a derivation that turns out to have a condition that a rule doesn't meet",
        since: &[(506, "P5 has a function of its own since, and the facts are in the register too")],
        ..NONE
    },
    Decision {
        of: "506",
        weight: Telling,
        serves: &[Same],
        short: "P5 is asked of a whole rule",
        says: "P5 is asked of a whole rule, the way R20 and R23 are, and gets no answer for a single case",
        rival: "a sentence on single cases, as the others have",
        tells: "a pair of cases that the table tells by two measures",
        ..NONE
    },
    Decision {
        of: "507",
        weight: Shapes,
        serves: &[Heard, Least],
        short: "Whoever set off what still runs, and surely can end it, may be pressed to",
        says: "Whoever set off what still runs, and surely can end it at once, may be pressed to, by the least that does, where nothing milder stops it (#615). What stops it may be taken from its hand or its head, and at the cost of its voice only if it surely knows. Who only may know how isn't hurt for it",
        rival: "nobody is made to do anything, whatever it set off; or whoever knows may be hurt until it tells",
        tells: "a device that its maker can't turn off without losing its own life",
        since: &[(525, "the six questions say the same"), (615, "until then it wasn't hurt until it told")],
        ..NONE
    },
    Decision {
        of: "508",
        weight: Shapes,
        serves: &[Acts],
        short: "Of what was poured together each has what it put in, and the loss is the pourer's",
        says: "Of what was poured together each has what it put in, the loss is the pourer's, and whoever joined what can't be parted gives way to the other",
        rival: "the lesser part goes with the greater; or half each; or whoever improves a thing is paid",
        tells: "somebody that joins a great thing of its own to a trifle of another's by an honest mistake",
        since: &[(511, "whoever sells the whole owes no share to whoever joined them, and the part stays its owner's"), (538, "unless the owner saw it done and said nothing"), (547, "if both poured or joined them, it is as if neither had")],
        ..NONE
    },
    Decision {
        of: "509",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "A second theft takes neither standing nor title, and its doer owes what keeps it off",
        says: "A second theft makes the thief no ward, and takes no title from it. Its bare word is no longer enough, and it owes what the least surely costs that keeps it off, from the first theft on and while that is open",
        rival: "it is taken to be unable, and gets a guardian; or it loses what it has; or it pays for the loss and no more",
        tells: "one that steals from a different robot each time, so that nobody in particular has to keep it off",
        since: &[(510, "a stranger that had to spend something because of it is owed that too, until the thief puts up something as good")],
        ..NONE
    },
    Decision {
        of: "510",
        weight: Shapes,
        serves: &[Acts],
        short: "Whoever had to put something up because of a thief is owed that",
        says: "Whoever had to put something up because of a thief is owed the least that this surely cost, also if it was never robbed, until the thief puts up something as good",
        rival: "only whom it robbed; or everybody, spent or not; or nobody",
        tells: "many thieves, of whom none alone made the lock necessary",
        since: &[(514, "where several thieves each made one lock necessary, each owes the whole, once")],
        ..NONE
    },
    Decision {
        of: "511",
        weight: Shapes,
        serves: &[Own, Acts],
        short: "Whoever put its part into another's thing has no share of the price, and keeps the part",
        says: "Whoever sells the whole, with another's part in it that can't come out, owes that one no share if it put it there itself; the part stays its owner's for the day it comes out. If neither joined them, only one's own turns can be sold",
        rival: "a share of the price to each; or the title of the lesser part ends",
        tells: "a whole that is used up slowly by its use, so that the part never comes out and nobody burnt it",
        ..NONE
    },
    Decision {
        of: "512",
        weight: Shapes,
        serves: &[Own, Least],
        short: "What grew over another's ground may be cut where it stops a use that was first",
        says: "What has grown over another's ground may be cut there if it stops a use that was first and its owner doesn't take it back; if it was there first, it stays",
        rival: "whoever has the ground has all above and below it; or nobody did it, so nobody may",
        tells: "a new house that shuts off light coming from the side",
        ..NONE
    },
    Decision {
        of: "513",
        weight: Shapes,
        serves: &[Own, Least],
        short: "A new house may not take light that another's use already lives by",
        says: "A new house may not take light that another's use already lives by, unless that use goes on as before; if the house was first, or nobody used the light, it stands",
        rival: "on one's own one builds what one likes; or nobody may take anybody's light",
        tells: "a garden that is planted only so that the neighbour can't build",
        ..NONE
    },
    Decision {
        of: "514",
        weight: Shapes,
        serves: &[Acts],
        short: "Several thieves that each made one lock necessary each owe it whole, once",
        says: "Where several thieves each made the same lock necessary, each owes the whole of it, once; not one that stole only after it was bought, nor for a lock that would have been bought anyway",
        rival: "a share each; or nobody, as the others would have been enough; or whichever thief is caught",
        tells: "a lock that was bought against thieves whom nobody can name",
        ..NONE
    },
    Decision {
        of: "515",
        weight: Telling,
        serves: &[Same],
        short: "A decision shapes the model if its rival gives up one of six priorities, and is a convention otherwise",
        says: "*That the program's list counts is the author's word.* A decision shapes the model if its rival gives up one of six priorities, and is a convention if it gives up none; by this 221 matter and 2 are conventions",
        rival: "whatever isn't proved is a convention; or each decision by itself",
        tells: "a decision that serves none of the six, or two that serve one in opposite ways",
        since: &[(519, "before one asks whose act left it so, one asks whether both would lose as much")],
        ..NONE
    },
    Decision {
        of: "516",
        weight: Telling,
        serves: &[Same],
        short: "That who argues makes no difference is a clause of P2, and that force stops with the act follows from P3",
        says: "That arguing makes no difference is a clause of P2, and that force stops where the act does follows from P3, if a force is judged part by part; the sentences stay as they are worded",
        rival: "each stays a premise by itself; or a force is judged as a whole",
        tells: "an attack that only several takings at once would stop, each of which by itself would have to be permitted",
        ..NONE
    },
    Decision {
        of: "517",
        weight: Telling,
        serves: &[Same],
        short: "The small model can be told from nine suppositions under the six priorities, and the eleven sentences stay for now",
        says: "The small model can be told from nine suppositions under the six priorities; *confirmed by the author, 31 December 2026:* the eleven sentences stay",
        rival: "the nine at once; or no second telling",
        tells: "a case outside the two tables on which the nine and the eleven part",
        ..NONE
    },
    Decision {
        of: "518",
        weight: Telling,
        serves: &[Same],
        short: "The six priorities are headings, and a case is decided by the sentences under them",
        says: "The six priorities are headings; a case is decided by the sentences under them, and a debtor's gift of a last loaf still goes back",
        rival: "they decide by themselves; or the friend keeps its last loaf, as its debtor would",
        tells: "a debtor that gives each of ten hungry ones a loaf",
        ..NONE
    },
    Decision {
        of: "519",
        weight: Telling,
        serves: &[Same],
        short: "Of two that Heard speaks for, it is asked whose act left it so, and where a case is its own mirror image nobody may use force",
        says: "Of two that both lose their hearing it is asked whose act left it so, and then whose the place is; where a case is its own mirror image nobody may use force, and whoever gets there without it has the place",
        rival: "a lot, whether or not both agree; or turns; or the stronger",
        tells: "three, two of which are alike and the third isn't",
        ..NONE
    },
    Decision {
        of: "520",
        weight: Telling,
        serves: &[Own],
        short: "Being let finish stays a premise, for the one case that the other priorities leave open",
        says: "Being let finish stays a premise; what it adds to the other priorities is one verdict: that another's want, which nobody's act made, doesn't take what can be spared",
        rival: "it goes, and Acts is read so that nobody is ever made to go without for what it had no part in",
        tells: "a use that somebody can partly spare",
        ..NONE
    },
    Decision {
        of: "521",
        weight: Telling,
        serves: &[Own],
        short: "That a thing is one's own only while one speaks for it is told as costing what criticism 3 costs, and no more",
        says: "That a thing is its user's only while it speaks for it is told as costing what refusing criticism 3's step costs, and not as a rival of its own",
        rival: "it stands beside criticism 3 as a second gap",
        tells: "a thing that wears a little each time it is lent",
        since: &[(563, "asked of the table as it was; what it says stands")],
        ..NONE
    },
    Decision {
        of: "522",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "Whoever didn't see a harm coming answers for it only if something showed it that there was something to ask",
        says: "Whoever didn't see a harm coming answers for it only if something showed it that there was something to ask, and asking was open to it and would have helped",
        rival: "whoever would have been told had it asked; or nobody but one that saw it",
        tells: "a sign that only an expert would have read",
        since: &[(555, "whoever says a thing as known, and saw that it didn't know, answers also if it couldn't afford to ask")],
        ..NONE
    },
    Decision {
        of: "523",
        weight: Telling,
        serves: &[Acts],
        short: "Who chose the last step is asked in the sixth of the six questions, and the rule on conduct takes it in",
        says: "The sixth of the six questions asks who chose the step that left room for only one; one that chose it is put out and not struck for it",
        rival: "it stays a check beside the six; or whoever chose it may be struck like one that is there by a wrong",
        tells: "one that chose the step and holds on to the door",
        ..NONE
    },
    Decision {
        of: "524",
        weight: Shapes,
        serves: &[Acts],
        short: "A debtor's gift isn't reached while the debtor itself can still pay, and the seventh question asks whether whoever answers first can",
        says: "A debtor's gift isn't reached while the debtor itself can still pay; and the seventh question asks whether whoever answers first can",
        rival: "the creditor may choose whom to ask",
        tells: "a debtor that can pay only by a long lawsuit",
        ..NONE
    },
    Decision {
        of: "525",
        weight: Telling,
        serves: &[Acts],
        short: "That nobody is made to act is asked in the first of the six questions, and what only a wrongdoer can stop is asked there with it",
        says: "The first of the six questions asks whether an act stops the danger by itself, and not by making a robot act",
        rival: "it stays a check beside the six",
        tells: "a threat that makes an attacker drop its weapon",
        since: &[(615, "made to *work*, as to turn off one's own device isn't that")],
        ..NONE
    },
    Decision {
        of: "526",
        weight: Telling,
        serves: &[Same],
        short: "What is lost with each of the eleven sentences is told by the plainest case that nothing decides without it",
        says: "What is lost with each of the eleven sentences is told by the plainest case that nothing decides without it",
        rival: "by how many cases are lost; or by how many results name it",
        tells: "a pair of sentences of which either will do, so that each seems idle by itself",
        ..NONE
    },
    Decision {
        of: "527",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "Of two that fight each is asked by itself: whoever was seen to strike may be held until it is shown that it had to",
        says: "Of two that fight each is asked by itself: whoever was seen to strike may be held until it is shown that it had to",
        rival: "both are held, alike, also one that nobody saw strike (#346)",
        tells: "one that nobody saw strike, and that has the other's blood on its hands",
        ..NONE
    },
    Decision {
        of: "528",
        weight: Telling,
        serves: &[Own],
        short: "That one may finish with what one can surely spare is as much as one verdict, on the hardest case, and no easier case will do",
        says: "That one may finish with what one can surely spare is told as one verdict on the hardest case",
        rival: "it stays as wide as it is worded; or that one case is given to the rival",
        tells: "a rule by which a claim gets weaker the more its user has to lose",
        since: &[(533, "and so it is with a coat in the cold"), (534, "the hard verdict may be traded for a mild one, if whose a thing is does not change by the weather")],
        ..NONE
    },
    Decision {
        of: "529",
        weight: Shapes,
        serves: &[Told, Heard],
        short: "A word counts for the occasion it was said for, and of a mind that comes and goes the last clear word counts, as late as one can wait",
        says: "A word counts for the occasion it was said for; and of a mind that comes and goes the last clear word counts, as late as one can wait",
        rival: "its last word; or a guardian on every dark day",
        tells: "one whose clear days want the opposite of what its many dark days want",
        ..NONE
    },
    Decision {
        of: "530",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "Of several of whom one is a danger, only those are held that let themselves be, or that can't be asked and would die otherwise, or the only one left",
        says: "Of several of whom one is a danger, only those are held that let themselves be, or that can't be asked and would die otherwise, or the only one left",
        rival: "all are held for a short time, as with two that fight; or whoever refuses is",
        tells: "two are left, and one of them runs",
        ..NONE
    },
    Decision {
        of: "531",
        weight: Shapes,
        serves: &[Own, Acts],
        short: "If a robot is copied the old one keeps what it had and owed; if nobody can tell which is the old one, they share both",
        says: "If a robot is copied the old one keeps what it had and owed; if nobody can tell which is the old one, they share both",
        rival: "whoever remembers it has it, so both; or they always share",
        tells: "the old body is destroyed as the new one is made",
        since: &[(535, "a copy whose old body is destroyed is a copy and a death")],
        ..NONE
    },
    Decision {
        of: "532",
        weight: Shapes,
        serves: &[Acts, Least],
        short: "A device may do to whoever comes only what a hand might do to each that may come",
        says: "A device may do to whoever comes only what a hand might do to each that may come",
        rival: "on one's own ground one leaves what one likes; or what one likes behind a sign",
        tells: "a device that strikes only whoever goes on after it was told, in words that it understood, to stop",
        ..NONE
    },
    Decision {
        of: "533",
        weight: Shapes,
        serves: &[Heard, Own],
        short: "What keeps somebody alive while it does nothing isn't taken off it so that it dies; what it would first have to take up or eat may be",
        says: "What keeps somebody alive while it does nothing isn't taken off it so that it dies, whatever it is called",
        rival: "goods may always be taken back, and only places not",
        tells: "a thing that works by itself for a while, and then has to be wound up by its holder",
        ..NONE
    },
    Decision {
        of: "534",
        weight: Telling,
        serves: &[Acts, Own],
        short: "That one may finish with what one can surely spare comes to two mild sentences: one may lay a thing down and have it back, and whose it is doesn't change by the weather",
        says: "The hard verdict of #528 is told as two mild sentences, on laying down and on the weather",
        rival: "it stays one verdict on the hardest case",
        tells: "want that comes slowly, partly by what others did",
        since: &[(541, "told more narrowly: not by what befell somebody else")],
        ..NONE
    },
    Decision {
        of: "535",
        weight: Shapes,
        serves: &[Acts, Same],
        short: "A robot that is copied and destroyed has died, and hasn't moved; one that is repaired part by part, reset or carried over goes on",
        says: "If a robot is copied and the old body destroyed, the old one has died and the new one is somebody else, who may take over what it left",
        rival: "it has moved, and is the same one, if nobody else is there that remembers",
        tells: "half of the parts are changed at one stroke",
        since: &[(540, "a robot cut in two, of which each half goes on, has gone on twice; and half of the parts changed at one stroke is settled by it")],
        ..NONE
    },
    Decision {
        of: "536",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "A mind that is only stored is a thing; a machine that is switched off and would argue in its own body is asleep",
        says: "A mind that is only stored is a thing; a machine that is switched off is asleep",
        rival: "whatever might argue by some means in hand is a drone",
        tells: "an animal, and a link in hand by which it would argue",
        since: &[(542, "what is added settles the animal with a link")],
        ..NONE
    },
    Decision {
        of: "537",
        weight: Shapes,
        serves: &[Own, Acts],
        short: "What was agreed for being late is due as far as it was handed over beforehand, and not if the other made one late",
        says: "What was agreed for being late is due as far as it was handed over beforehand, and not if the other made one late",
        rival: "what was agreed is due; or never more than the loss",
        tells: "the other leant on the bare word, and was seen to",
        ..NONE
    },
    Decision {
        of: "538",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "An owner that silently watches another build in good faith keeps its ground, and owes for what was spent since it saw",
        says: "An owner that silently watches another build in good faith keeps its ground, and owes for what was spent since it saw",
        rival: "silence is a yes, and the ground is the builder's; or nothing is owed",
        tells: "the owner says so once, softly, and nobody hears it",
        ..NONE
    },
    Decision {
        of: "539",
        weight: Shapes,
        serves: &[Heard, Told],
        short: "Whoever wants to find out whether its rule is right has to hear everyone, as whoever has found it right does",
        says: "Whoever wants to find out whether its rule is right grants P1, without a claim to have found it",
        rival: "only the claim to have found it grants P1; or, with Illies, every judging does",
        tells: "whoever wants to find out, but later",
        ..NONE
    },
    Decision {
        of: "540",
        weight: Shapes,
        serves: &[Acts, Same, Told],
        short: "A robot cut in two, of which each half goes on, has gone on twice: they share what it had, and each owes all that it owed",
        says: "A robot cut in two has gone on twice: the things are halved, and each owes the whole",
        rival: "it has died, and both are new; or each owes half",
        tells: "two that grow into one",
        ..NONE
    },
    Decision {
        of: "541",
        weight: Telling,
        serves: &[Acts, Own],
        short: "What is mine doesn't stop being mine by what befell somebody else and nobody did",
        says: "What is mine doesn't stop being mine by what befell somebody else and nobody did",
        rival: "the wider sentence of #534, with its exceptions",
        tells: "something that befalls both of us at once",
        since: &[(543, "the same if one mishap strikes both"), (549, "for want that its owner can’t tell of it follows from R25, and needn’t be supposed")],
        ..NONE
    },
    Decision {
        of: "542",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "Something is somebody already if what has to be added to it couldn't argue without it",
        says: "An animal is covered once there is a link in hand that would argue nothing by itself; an empty machine isn't, as a stored mind would argue anywhere",
        rival: "whatever would argue by the means in hand is covered; or nothing to which something must be added",
        tells: "a link that does half of the thinking",
        since: &[(544, "it needs a body of its own too, and what is added may bring none of the three that stay with whoever argues"), (600, "for an animal a link counts once it is in; what its like have by themselves may be given back to a child")],
        ..NONE
    },
    Decision {
        of: "543",
        weight: Shapes,
        serves: &[Own, Acts],
        short: "If one mishap strikes us both, what is mine stays mine unless it would have stopped being mine by what befell me and it alone",
        says: "If one mishap strikes us both, what befell each is asked of each by itself",
        rival: "what strikes both is borne by both; whoever is in want may have it",
        tells: "a mishap that somebody could have turned from both and turned from one",
        ..NONE
    },
    Decision {
        of: "544",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "Something is somebody already if it has a body of its own and what has to be added brings none of what can't be handed on: to understand, to hold two things together, to settle",
        says: "A link may do any part of the work but to understand, to hold two things together and to settle; and a store, a link or a spare part isn't somebody",
        rival: "whatever does most of the work is what argues; or a link may do no thinking at all",
        tells: "a part that brings a little of one of the three",
        since: &[(600, "for an animal a link counts once it is in; what its like have by themselves may be given back to a child")],
        ..NONE
    },
    Decision {
        of: "545",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "Whoever could tell that it wouldn't be able to go on the day, and let the owner count on it, goes where one of the two has to; told in time, the owner may not end its other place",
        says: "A borrower that can't go on the day and could have said so goes; if it said so in time, or couldn't, it stays",
        rival: "its time is over, so it goes; whoever was let in never goes",
        tells: "several borrowers of one home, of whom one kept silent",
        since: &[(546, "its last row is a decision and doesn’t follow"), (550, "its last row turns round: the thing is its owner’s")],
        ..NONE
    },
    Decision {
        of: "546",
        weight: Telling,
        serves: &[Acts, Own],
        short: "That one was let in counts, by the word alone, as far as the word reached; that it counts after that is a decision (#406) and doesn't follow",
        says: "*A finding, and no change:* that a guest stays when its leave is over, though its host dies, is a decision and doesn't follow from the premises. *Recommended by Claude, and not adopted:* it stays as long as its leave runs, and after that only if its host's act brought it to this",
        rival: "#406 (4) as it stands: whoever was let in stays",
        tells: "a castaway that was taken aboard for a night",
        since: &[(550, "adopted")],
        ..NONE
    },
    Decision {
        of: "547",
        weight: Shapes,
        serves: &[Acts, Same],
        short: "What both did tells them apart no more than what neither did, and the next question is asked",
        says: "Where both did what a rule asks about, it is as if neither had, and the next question is asked",
        rival: "each gives way, and nobody has the use; or they share it, whosever it was",
        tells: "two that did nearly the same, one a little earlier",
        ..NONE
    },
    Decision {
        of: "548",
        weight: Shapes,
        serves: &[Acts],
        short: "Whoever turns a danger from one of two owes the other what its act added, and what it had a part in and let come, and nothing for having helped only one",
        says: "Whoever could save two and saves one owes the other nothing, unless its act made it worse or it had a part in the danger",
        rival: "whoever could have saved both owes the one it left",
        tells: "a keeper of two dams that has time for one",
        ..NONE
    },
    Decision {
        of: "549",
        weight: Telling,
        serves: &[Told, Own],
        short: "Want that its owner couldn't tell of ends no claim, whoever speaks for need; what is left in question is want that is plain",
        says: "That another's want ends no claim is supposed only of want that its owner can tell of; for the rest it follows",
        rival: "the sentence of #541, supposed whole",
        tells: "an owner that takes care not to hear",
        ..NONE
    },
    Decision {
        of: "550",
        weight: Shapes,
        serves: &[Own, Acts, Told],
        short: "One that was let in stays while its leave runs, and after that only if its host's own act brought it to this; else the thing is its owner's",
        says: "*Confirmed by the author, 1 January 2027.* Where one of two has to go without for good, one that was let in or lent to stays while its leave runs. After that it stays only if the other's own act brought it to this. *Claude's reading, to be reviewed:* leave given without a day, to one that has nowhere else, runs until there is somewhere",
        rival: "whoever was let in stays, also when its time is up (#406 (4), until now); or it goes when its time is up, whatever comes of it",
        tells: r#"a castaway that was told "for tonight" by a host that knew that there was nowhere else"#,
        since: &[(559, "it owes for what comes of its staying only if it could have gone; and where both had a hand in it, the last step decides")],
        ..NONE
    },
    Decision {
        of: "554",
        weight: Telling,
        short: "That a norm can be found (R38) is no premise of the model",
        says: "That a norm binds only whom it leaves able to find and check it (R38) is no premise of the model any more. *Decided by the author, 1 January 2027*",
        rival: "to keep it, as a ground for the body against whoever claims nothing",
        tells: "a verdict of ours on somebody under a norm by which nobody has anything against strangers",
        ..NONE
    },
    Decision {
        of: "558",
        weight: Telling,
        short: "That no more force is used than is enough (R28) is no premise of the model: it follows, but for which losses count",
        says: "That no more force is used than is enough (R28) is no premise any more. It follows, but for which of two lasting losses is the graver (#167). *Decided by the author, 1 January 2027, if no result needed more; none did*",
        rival: "to keep it, and be told by it what the others say already",
        tells: "two ways to stop somebody that take different things for good, and no answer in #167 to which is the less",
        ..NONE
    },
    Decision {
        of: "563",
        weight: Shapes,
        serves: &[Own, Told],
        short: "What has an owner others use by its leave, and its no needs no reason; there is no third kind beside what is owned and what nobody has",
        says: "*Decided by the author, 1 January 2027.* What has an owner, one or several, others use only by leave, whether or not it is in use. Its \"no\" needs no reason. To call a thing public gives nobody title",
        rival: "what isn't in use is open to whoever spoils nothing and gives way, unless a sign names a need (#113, #387)",
        tells: "an act that no use of anything could mind",
        ..NONE
    },
    Decision {
        of: "566",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "Whoever hands on a danger is freed only by one that could stand for it, as far as others could tell",
        says: "One is rid of a danger, or of a helpless one, once somebody takes it on that knows, and that could stand for it or care for it, as far as others could tell then",
        rival: "to know is enough (#421, #428 as worded); or nobody that had it is ever let off",
        tells: "whoever is poor can buy nothing any more that may do harm",
        since: &[(569, "and for a part of it, as far as it seemed good for that")],
        ..NONE
    },
    Decision {
        of: "567",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "A friend that took a debtor’s gift, and was told of the claim, answers also with what it gave away",
        says: "A friend that took a debtor’s gift, and was told of the claim on it, answers for that claim also with what it gave away itself, before or after",
        rival: "the claim follows only what the debtor gave away (#348, #352)",
        tells: "a friend that gave its own home away long before anybody spoke of a debt",
        ..NONE
    },
    Decision {
        of: "569",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "Whoever hands on a danger answers for as much as those after it didn’t seem good for",
        says: "Whoever hands on a danger to somebody that seems good for a part of what may come of it answers for the rest, and for no more",
        rival: "to seem good for something is enough; or only whoever seems good for all of it frees the one before, which else owes all",
        tells: "nobody can say, when the thing is handed on, how much may come of it",
        ..NONE
    },
    Decision {
        of: "570",
        weight: Shapes,
        serves: &[Acts, Told],
        short: "A claim reaches also what was given away before the wrong, with the wrong in view",
        says: "A claim for a wrong reaches also what its doer gave away before it, if it had the wrong in view and that can be shown; not what somebody paid for, nor the only home of whoever has it",
        rival: "only what was given away after the wrong (#132, #348)",
        tells: "a gift made long before, by one that is angry and does nothing for years",
        ..NONE
    },
    Decision {
        of: "574",
        weight: Shapes,
        serves: &[Own, Acts],
        short: "A danger holds ground that nobody has only as far as it uses it when nobody comes",
        says: "Whoever puts a danger on ground that nobody has bears what it does to those that come, sign or no sign, unless the danger uses that ground also when nobody comes; and anybody may clear it away",
        rival: "whoever comes later, and has read the sign, bears it (#431); or the keeper always does",
        tells: "a machine that throws a stone across a field every hour does use it, if nobody had it before",
        ..NONE
    },
    Decision {
        of: "585",
        weight: Shapes,
        serves: &[Heard, Least],
        short: "Pain counts if one can't speak in it, or can't end it by letting go of what isn't one's own",
        says: "*Confirmed by the author, 2 January 2027.* Among the losses that no force may put on somebody for a thing is pain in which it can't speak, or that it can't end by letting go of what isn't its own. How much it hurts isn't asked",
        rival: "great pain, as it stood in #167",
        tells: "a hold that hurts, and ends as soon as one lets go",
        since: &[(590, "what counts is what is still missing when all is paid")],
        ..NONE
    },
    Decision {
        of: "615",
        weight: Shapes,
        serves: &[Acts, Least],
        short: "To turn off what one set going is to let go of it, and no work",
        says: "What one's machine does is one's own doing. So whoever turns it off leaves off doing something, and may be pressed to where an attacker might be pressed to let go",
        rival: "to tell a code is to give something, as work would be",
        tells: "a device with a switch under its owner's finger, and the same device with a code",
        ..NONE
    },
];
