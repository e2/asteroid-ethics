//! Which criticisms of a proposed ethic for everybody count? Every way the world and the proposal may be is gone through. A criticism is what it has shown; it changes something
//! only if that change is right in *every* state in which what it has shown is so, since nobody can see which state is the true one. See README.md.

mod common;
mod exchange;

use std::env;

/// The world and the proposal, as they are and not as anybody knows them to be.
#[derive(Clone, Copy, Debug)]
struct State {
    /// there is an ethic for everybody
    exists: bool,
    /// whether there is one can be settled (0); it can't, and that can be shown (1); it can't, and that can't be shown (2)
    settle: u8,
    /// the proposal is that ethic
    right: bool,
    /// two of its premises can't both be so
    clash: bool,
    /// a step doesn't follow from what comes before it
    gap: bool,
    /// a premise is false
    untrue: bool,
    /// a premise hasn't been shown
    unproved: bool,
    /// another proposal, with another verdict, meets the same standard as well as this one
    rival: bool,
    /// there is a case that it says nothing about
    hole: bool,
    /// its way of searching or of making itself heard does what an accepted norm forbids
    wrongs: bool,
    says_proved: bool,
    says_only: bool,
    says_all: bool,
}

/// Every state in which these things can be so together.
fn states() -> Vec<State> {
    let mut all = vec![];
    for code in 0..3u32 << 12 {
        let bit = |i: u32| code >> i & 1 == 1;
        let s = State {
            exists: bit(0),
            settle: (code >> 12) as u8,
            right: bit(1),
            clash: bit(2),
            gap: bit(3),
            untrue: bit(4),
            unproved: bit(5),
            rival: bit(6),
            hole: bit(7),
            wrongs: bit(8),
            says_proved: bit(9),
            says_only: bit(10),
            says_all: bit(11),
        };
        let sound = !s.clash && !s.gap && !s.untrue;
        let proved = sound && !s.unproved;
        let fits = (!s.right || (s.exists && !s.clash && !s.untrue)) // what is right exists, and holds nothing false
            && (!sound || s.right) // true premises and good steps give a true conclusion
            && (!s.untrue || s.unproved) // nothing false has been shown
            && (!proved || (s.settle == 0 && !s.rival)); // once it is proved, it is settled, and nothing else is as good
        if fits {
            all.push(s);
        }
    }
    all
}

type Holds = fn(&State) -> bool;

/// What a criticism may have shown. The last three can be read off the proposal and needn't be shown.
const SHOWN: [(&str, &str, Holds); 12] = [
    ("clash", "two of its premises can't both be so", |s| s.clash),
    ("gap", "a step doesn't follow, or a word is used in two ways", |s| s.gap),
    ("false", "a premise is false", |s| s.untrue),
    ("unproved", "a premise hasn't been shown", |s| s.unproved),
    ("rival", "another proposal meets the same standard and gives another verdict", |s| s.rival),
    ("hole", "there is a case it says nothing about", |s| s.hole),
    ("none", "there is no ethic for everybody", |s| !s.exists && s.settle == 0),
    ("unsettled", "whether there is one can't be settled", |s| s.settle == 1),
    ("wrongs", "the way it is sought does what an accepted norm forbids", |s| s.wrongs),
    ("says-proved", "(the proposal calls itself proved)", |s| s.says_proved),
    ("says-only", "(the proposal calls itself the only one)", |s| s.says_only),
    ("says-all", "(the proposal says that it covers every case)", |s| s.says_all),
];

/// What may have to change, and when that is right.
const CHANGES: [(&str, Holds); 9] = [
    ("reject the proposal", |s| !s.right),
    ("withdraw the argument as it stands", |s| s.clash || s.gap || s.untrue),
    ("stop calling it proved", |s| s.says_proved && (s.clash || s.gap || s.unproved)),
    ("stop calling it the only one", |s| s.says_only && s.rival),
    ("stop saying that it covers every case", |s| s.says_all && s.hole),
    ("set it beside the rival and compare", |s| s.rival),
    ("end the search for an ethic", |s| !s.exists && s.settle == 0),
    ("give up proof, and compare instead", |s| s.settle == 1),
    ("change the way of searching", |s| s.wrongs),
];

/// What raising any criticism supposes. Whoever raises one grants these; whoever raises none isn't refuted.
const SUPPOSED: [&str; 4] = [
    "somebody can follow a reason, and there is somebody to give it to",
    "reasons decide, and not who gives them",
    "a thing and its contrary aren't both so",
    "proposals may be made, objected to and changed",
];

/// Kinds of criticism: a name, what it has shown (by name, with what the proposal claims), and which of `SUPPOSED` it denies.
const KINDS: [(&str, &[&str], Option<usize>); 24] = [
    ("Two premises contradict each other", &["clash"], None),
    ("A step doesn't follow, or a word changes its meaning", &["gap"], None),
    ("The same, of a proposal that calls itself proved", &["gap", "says-proved"], None),
    ("A premise is false, shown by proof or from what the proposer grants", &["false"], None),
    ("A premise isn't proved, and the proposal says that it is", &["unproved", "says-proved"], None),
    ("A premise isn't proved, and the proposal says so itself", &["unproved"], None),
    ("Another proposal does as well by the same standard, and this one calls itself the only one", &["rival", "says-only"], None),
    ("Another proposal does as well by the same standard", &["rival"], None),
    ("Another proposal, held to a lower standard or to none", &[], None),
    ("It says nothing about a case, and claims to cover all", &["hole", "says-all"], None),
    ("It says nothing about a case", &["hole"], None),
    ("Its verdict seems wrong, and nothing more", &[], None),
    ("Its verdict seems wrong, and a rival at the same standard avoids it", &["rival"], None),
    ("It could be wrong", &[], None),
    ("I don't accept that premise", &[], None),
    ("Look who says it, or why", &[], Some(1)),
    ("There is no ethic for everybody, with a proof", &["none"], None),
    ("There is no ethic for everybody, without one", &[], None),
    ("It can't be settled, with a proof", &["unsettled"], None),
    ("It can't be settled, without one", &[], None),
    ("This way of searching wrongs somebody, by a norm that is accepted", &["wrongs"], None),
    ("Nobody ought to propose, criticise or search", &[], Some(3)),
    ("Reasons decide nothing, or nobody can know anything", &[], Some(0)),
    ("A contradiction is no objection", &[], Some(2)),
];

const TRUTHS: [&str; 6] = [
    "there is one, and it can be settled",
    "there is one, it can't be settled, and that can be shown",
    "there is one, it can't be settled, nor that be shown",
    "there is none, and it can be settled",
    "there is none, it can't be settled, and that can be shown",
    "there is none, it can't be settled, nor that be shown",
];

fn truth(s: &State) -> usize {
    s.settle as usize + if s.exists { 0 } else { 3 }
}

fn mask(names: &[&str]) -> Result<u32, String> {
    names.iter().try_fold(0, |m, n| SHOWN.iter().position(|s| s.0 == *n).map(|i| m | 1 << i).ok_or(format!("I don't know \"{n}\"; see: inquiry list")))
}

fn fits(s: &State, shown: u32) -> bool {
    (0..SHOWN.len()).all(|i| shown >> i & 1 == 0 || SHOWN[i].2(s))
}

/// What has to change once this much has been shown: whatever is right in every state that is left. Nothing if no state is.
fn changes(all: &[State], shown: u32) -> Option<Vec<usize>> {
    let left: Vec<&State> = all.iter().filter(|s| fits(s, shown)).collect();
    if left.is_empty() {
        return None;
    }
    Some((0..CHANGES.len()).filter(|c| left.iter().all(|s| CHANGES[*c].1(s))).collect())
}

fn letters(all: &[State], shown: u32) -> String {
    (0..6).map(|t| if all.iter().any(|s| fits(s, shown) && truth(s) == t) { (b'A' + t as u8) as char } else { '-' }).collect()
}

fn said(changed: &[usize]) -> String {
    if changed.is_empty() { "nothing".into() } else { changed.iter().map(|c| CHANGES[*c].0).collect::<Vec<_>>().join("; ") }
}

/// For each change, the smallest sets of things shown that force it.
fn smallest(all: &[State]) -> Vec<Vec<u32>> {
    let mut found: Vec<Vec<u32>> = vec![vec![]; CHANGES.len()];
    let mut sets: Vec<u32> = (0..1 << SHOWN.len()).collect();
    sets.sort_by_key(|m| m.count_ones());
    for m in sets {
        for c in changes(all, m).unwrap_or_default() {
            if !found[c].iter().any(|f| f & m == *f) {
                found[c].push(m);
            }
        }
    }
    found
}

fn names(m: u32) -> String {
    let n: Vec<&str> = (0..SHOWN.len()).filter(|i| m >> i & 1 == 1).map(|i| SHOWN[i].0).collect();
    n.join(" + ")
}

/// What an ethic for everybody may say of the search for it. Five acts: hindering others by force, not searching oneself, letting oneself die, taking another's means to stay alive, and searching.
/// An ethic is what it permits. One that binds everybody leaves each able to look for it, so it doesn't permit hindering, and it permits searching, since what forbids that could be found only by breaking it; and whoever has to stay alive may do what that takes.
const ACTS: [&str; 5] = ["hinder others by force", "not search oneself", "let oneself die", "take another's means where nothing else keeps one alive", "search, in ways that use nothing of others"];

fn ethics() -> Vec<u32> {
    (0..32).filter(|may| may & 1 == 0 && may >> 4 & 1 == 1 && (may >> 2 & 1 == 1 || may >> 3 & 1 == 1)).collect()
}

/// Whether what was shown could be so where there is no ethic, so that nobody could bring the right one instead.
fn beyond_repair(all: &[State], shown: u32) -> bool {
    all.iter().any(|s| fits(s, shown) && !s.exists)
}

fn report() -> String {
    let all = states();
    let mut o = format!("{} states of the world and the proposal\n\nHow things may be:\n", all.len());
    for (i, t) in TRUTHS.iter().enumerate() {
        o += &format!("  {} {}\n", (b'A' + i as u8) as char, t);
    }
    o += "\nThe least that forces each change:\n";
    for (c, sets) in smallest(&all).iter().enumerate() {
        o += &format!("  {:<40} {}\n", CHANGES[c].0, sets.iter().map(|m| names(*m)).collect::<Vec<_>>().join(", or "));
    }
    let alone: Vec<&str> = (0..9).filter(|i| !changes(&all, 1 << i).unwrap().is_empty()).map(|i| SHOWN[i].0).collect();
    let repair: Vec<&str> = (0..9).filter(|i| beyond_repair(&all, 1 << i)).map(|i| SHOWN[i].0).collect();
    o += &format!("\nMust a criticism bring something better?\n  changes something by itself, whatever the proposal claims: {}\n", alone.join(", "));
    o += &format!("  can be so where there is nothing better to bring:          {}\n", repair.join(", "));
    o += &format!("  a criticism that has shown nothing changes:                {}\n", said(&changes(&all, 0).unwrap()));
    o += &format!("  the same with a rival at the same standard:                {}\n", said(&changes(&all, mask(&["rival"]).unwrap()).unwrap()));
    let ethics = ethics();
    o += &format!("\nWhat the ethics that may be right say of the search ({} of 32 are left):\n", ethics.len());
    for (i, act) in ACTS.iter().enumerate() {
        let may = ethics.iter().filter(|e| *e >> i & 1 == 1).count();
        let shown = if may == 0 { "forbidden by all" } else if may == ethics.len() { "permitted by all" } else { "not settled" };
        o += &format!("  {act:<58} permitted by {may}: {shown}\n");
    }
    let live: Vec<_> = ethics.iter().filter(|e| *e >> 2 & 1 == 0).collect();
    o += &format!("  of those that forbid letting oneself die, {} of {} permit taking another's means\n", live.iter().filter(|e| **e >> 3 & 1 == 1).count(), live.len());
    o += "\nKinds of criticism, where each can be so, and what it changes:\n";
    for (name, shown, denies) in KINDS {
        let m = mask(shown).expect("known names");
        let changed = changes(&all, m).expect("it can be so");
        o += &format!("  {name}\n    {}  {}\n", letters(&all, m), said(&changed));
        if let Some(d) = denies {
            o += &format!("            it denies what raising it supposes: {}\n", SUPPOSED[d]);
        }
    }
    o
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let words: Vec<&str> = args.iter().map(String::as_str).collect();
    match words.split_first() {
        None => print!("{}", report()),
        Some((&"common", [])) => print!("{}", common::report()),
        Some((&"exchange", [])) => print!("{}", exchange::report()),
        Some((&"list", [])) => SHOWN.iter().for_each(|(n, d, _)| println!("{n:<12} {d}")),
        Some((&"check", shown)) => match mask(shown) {
            Err(e) => {
                eprintln!("{e}");
                std::process::exit(2);
            }
            Ok(m) => match changes(&states(), m) {
                None => println!("These can't all be so together: one of them hasn't been shown."),
                Some(c) => println!("What has to change: {}\nWhere it can be so: {}", said(&c), letters(&states(), m)),
            },
        },
        _ => {
            eprintln!("inquiry                      the whole table\ninquiry list                 what a criticism may have shown\ninquiry check NAME...        what has to change once that is shown\ninquiry exchange             a criticism over time: naming, looking, answering, mending\ninquiry common               which criticisms hit every alternative alike");
            std::process::exit(2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn after(shown: &[&str]) -> Vec<&'static str> {
        changes(&states(), mask(shown).unwrap()).unwrap().iter().map(|c| CHANGES[*c].0).collect()
    }

    #[test]
    fn what_shows_nothing_changes_nothing() {
        assert!(after(&[]).is_empty());
        // and what the proposal says of itself is no criticism of it
        assert!(after(&["says-proved", "says-only", "says-all"]).is_empty());
    }

    #[test]
    fn only_three_things_reject_a_proposal() {
        let sets: Vec<String> = smallest(&states())[0].iter().map(|m| names(*m)).collect();
        assert_eq!(sets, ["clash", "false", "none"]);
    }

    #[test]
    fn a_change_that_isnt_forced_would_be_wrong_somewhere() {
        // the standard is as strict as it can be: whatever it doesn't ask for is wrong in some state that is left
        let all = states();
        for m in 0..1 << SHOWN.len() {
            let Some(forced) = changes(&all, m) else { continue };
            for c in (0..CHANGES.len()).filter(|c| !forced.contains(c)) {
                assert!(all.iter().any(|s| fits(s, m) && !CHANGES[c].1(s)));
            }
        }
    }

    #[test]
    fn more_shown_never_takes_a_change_back() {
        let all = states();
        for m in 0..1 << SHOWN.len() {
            let Some(before) = changes(&all, m) else { continue };
            for i in 0..SHOWN.len() {
                if let Some(now) = changes(&all, m | 1 << i) {
                    assert!(before.iter().all(|c| now.contains(c)));
                }
            }
        }
    }

    #[test]
    fn no_kind_of_criticism_may_be_asked_for_a_repair() {
        // each thing that can be shown can be so where there is no right ethic to put in the proposal's place
        assert!((0..9).all(|i| beyond_repair(&states(), 1 << i)));
        // and one that shows nothing changes something as soon as it brings a rival
        assert!(after(&[]).is_empty() && !after(&["rival"]).is_empty());
    }

    #[test]
    fn only_hindering_and_searching_are_settled() {
        let e = ethics();
        assert!(e.iter().all(|m| m & 1 == 0 && m >> 4 & 1 == 1));
        assert!((1..4).all(|i| e.iter().any(|m| m >> i & 1 == 1) && e.iter().any(|m| m >> i & 1 == 0)));
    }

    #[test]
    fn the_readme_shows_the_report() {
        assert!(include_str!("../README.md").contains(&report()), "README.md doesn't hold the current report");
    }
}
