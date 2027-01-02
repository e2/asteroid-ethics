//! Rivals of choices we made, switched on in the tables of conduct and of things, so that they can be compared by what they change (#354). To add one, add a line to `rivals`; `AE_SHOW=1 ae justify second` prints its row for docs/variants.md.

use super::*;

/// A rival of a choice we made, as a verdict on the cases of one of the two tables.
enum Rival {
    Conduct(fn(&Facts) -> bool),
    Things(fn(&Thing) -> bool),
}

/// The rivals that can be switched on (#354): the choice, the result it comes from, and what the rival says.
fn rivals() -> Vec<(&'static str, u32, Rival)> {
    use Rival::*;
    vec![
        ("one without leave may be put out to die, if left no worse than without coming", 341, Conduct(|f| one_rule(&Facts { told_to_go: false, ..*f }))),
        ("a guest too, where a life is surely lost otherwise", 157, Conduct(|f| one_rule(&if f.why == Why::AtOnesThing && f.doing == Doing::NoWrong && f.stake == 3 && f.dies { Facts { doing: Doing::WithoutLeave, ..*f } } else { *f }))),
        ("one there by its own wrong bears the doubt whether it is left worse", 248, Conduct(|f| one_rule(&if f.doing == Doing::OwnWrong && f.worse == Worse::Perhaps { Facts { worse: Worse::No, ..*f } } else { *f }))),
        ("whoever acts may count that it may die, and not surely", 248, Conduct(|f| one_rule(&if f.may_die { Facts { stake: 3, ..*f } } else { *f }))),
        ("a danger may be killed that has done no wrong", 163, Conduct(|f| one_rule(f) || (f.why == Why::Danger && f.on < On::Thing && f.force == Force::Kill && one_rule(&Facts { on: On::Robot, doing: Doing::OwnWrong, guards: false, ..*f })))),
        ("whoever does wrong may be killed, whatever is at stake", 164, Conduct(|f| one_rule(f) || (f.on == On::Robot && f.doing == Doing::OwnWrong && f.is == Is::Surely && f.why < Why::ForItsSake && f.clear && !f.milder))),
        ("nobody is held on a doubt", 169, Conduct(|f| one_rule(f) && !(f.on < On::Thing && f.why == Why::Danger && f.is > Is::Surely))),
        ("a debtor's gift is collected at once, whoever lives in it", 352, Things(|t| may_have(t) || (t.how == How::Gift && t.act == Act::Have && (!t.givers_last || t.debt == Debt::InWantByIt)))),
        ("found food that would rot may be eaten", 563, Things(|t| may_have(t) || (may_have_until_563(t) && t.act == Act::Have))),
        ("what its owner isn't using is open to whoever gives way", 563, Things(|t| may_have(t) || (may_have_until_563(t) && t.act == Act::Use))),
        ("the same, asked of what its owner may need", 563, Conduct(one_rule_until_563)),
        ("a claim leaves the debtor nothing", 326, Things(|t| may_have(t) || (t.whose == Whose::Holders && t.debt > Debt::Nothing && t.act == Act::Have && may_have(&Thing { last: false, ..*t })))),
        ("a doer keeps the only place it lives in, also from one whose place it destroyed", 339, Things(|t| may_have(t) && !(t.kind == Sort::Place && t.last && t.act == Act::Have && t.debt == Debt::InWantByIt))),
        ("a debtor keeps its last even from whom its wrong brought to want", 337, Things(|t| may_have(t) && !(t.whose == Whose::Holders && t.act == Act::Have && t.debt == Debt::InWantByIt && (t.last || t.givers_last)))),
        ("whoever is in want may take what isn't its holder's last", 237, Things(|t| may_have(t) || (t.want && t.act == Act::Have && t.kind < Sort::Part && t.whose != Whose::Askers && !t.last))),
        ("title ends when the use does, but where somebody lives", 195, Things(|t| may_have(t) || (t.act == Act::Have && t.kind == Sort::Place && !t.busy && !t.last))),
        ("whoever got it in good faith keeps it", 74, Things(|t| may_have(t) && !(t.how == How::GoodFaith && t.act > Act::Use))),
    ]
}

/// What each rival changes (#354): cases that it permits and we forbid, and the other way round; those in which somebody dies or is silenced by the act, and is or isn't in the wrong; those in which somebody can't do without what is refused, or permitted; and the results that would have to go with it.
/// The page docs/variants.md is printed from this.
pub(super) fn variants() -> Check {
    switched_on().map(|(cases, _)| cases)
}

/// How many cases, and a row for each rival: docs/variants.md.
pub(super) fn switched_on() -> Result<(u64, Vec<String>), String> {
    let mut cases = 0u64;
    let mut rows = vec![];
    let (conduct, things) = (every_conduct(), every_thing());
    for (name, from, rival) in rivals() {
        // permits more, permits less; of the first: ends somebody that did no wrong, that did; of the second: somebody is lost for it; of the first: somebody is saved by it
        let mut n = [0u32; 6];
        let mut falls: std::collections::BTreeSet<u32> = Default::default();
        let mut one = |ours: bool, its: bool, says: Vec<(u32, bool)>, ends: bool, wrong: bool, lost: bool| {
            if ours != its {
                n[usize::from(ours)] += 1;
                n[2 + usize::from(wrong)] += u32::from(its && ends);
                n[4] += u32::from(ours && lost);
                n[5] += u32::from(its && lost);
                falls.extend(says.iter().filter(|s| s.1 != its).map(|s| s.0));
            }
        };
        match rival {
            Rival::Conduct(v) => {
                for f in &conduct {
                    cases += 1;
                    let ends = f.on < On::Thing && (f.force == Force::Kill || (f.told_to_go && f.dies));
                    one(one_rule(f), v(f), table(f, true), ends, f.doing == Doing::OwnWrong && f.on == On::Robot, f.stake == 3);
                }
            }
            Rival::Things(v) => {
                for t in &things {
                    cases += 1;
                    let ends = t.act > Act::Use && t.how > How::NotInHand && ((t.kind == Sort::Place && t.last) || t.kind == Sort::Part);
                    let wrong = t.how == How::ByWrong || (t.how == How::InOwnRight && t.debt > Debt::Nothing);
                    one(may_have(t), v(t), thing_table(t, true), ends, wrong, t.want);
                }
            }
        }
        if n[..2] == [0; 2] {
            return fail("a rival that changes nothing", name);
        }
        let falls: Vec<String> = falls.iter().map(|r| format!("#{r}")).collect();
        rows.push(format!("| {name} | #{from} | {} | {} | {} | {} | {} | {} | {} |", n[0], n[1], n[2], n[3], n[5], n[4], falls.join(", ")));
    }
    Ok((cases, rows))
}
