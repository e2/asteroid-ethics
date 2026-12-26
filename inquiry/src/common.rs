//! Which criticisms hit every alternative alike? First the alternatives about what morals are, found by asking yes or no until none is left out; then every rule for one small conflict.
//! See common.md.

/// What a position says of moral claims. Each question is asked only where the ones before leave it open, so every course of answers ends at one place, and there is no other.
#[derive(Clone, Copy, PartialEq, Debug)]
struct Position {
    /// moral claims can be true or false
    says: bool,
    /// some that tell somebody what to do are true
    some: bool,
    /// some are true for everybody
    for_all: bool,
    /// what makes them true is something in whoever they are for: what one accepts, or grants by arguing or acting
    in_us: bool,
    /// what makes them true is a fact like those of nature
    natural: bool,
    /// one can come to know them
    known: bool,
}

impl Position {
    fn name(&self) -> &'static str {
        match (self.says, self.some, self.for_all, self.in_us, self.natural) {
            (false, ..) => "neither true nor false (expressivism)",
            (_, false, ..) => "none is true (nihilism, error theory)",
            (_, _, false, ..) => "true for some only (relativism)",
            (_, _, _, true, _) => "true for all by what is in us (Kant, Gewirth, Habermas, Hoppe)",
            (.., true) => "true for all as facts of nature are (naturalism)",
            _ => "true for all by facts of their own (non-naturalism, a god's command)",
        }
    }
}

fn positions() -> Vec<Position> {
    let mut all: Vec<Position> = vec![];
    for code in 0..64u32 {
        let bit = |i: u32| code >> i & 1 == 1;
        let (says, some) = (bit(0), bit(0) && bit(1));
        let for_all = some && bit(2);
        let in_us = for_all && bit(3);
        let p = Position { says, some, for_all, in_us, natural: for_all && !in_us && bit(4), known: some && bit(5) };
        if !all.contains(&p) {
            all.push(p);
        }
    }
    all
}

type Hits = fn(&Position) -> bool;

/// Known criticisms, and at which answers they are aimed. That the first three hit everything can be shown (common.md). The others are put here by hand, as they are commonly used.
const CRITICISMS: [(&str, Hits); 14] = [
    ("What is that based on? It ends in a premise", |_| true),
    ("Somebody denies it", |_| true),
    ("It could be wrong", |_| true),
    ("No ought follows from what is", |p| p.in_us || p.natural),
    ("But is that good? (the open question; Moore)", |p| p.natural),
    ("Such facts would be like nothing else (Mackie)", |p| p.for_all && !p.in_us && !p.natural),
    ("Why should I care?", |p| p.for_all),
    ("We would believe it if it were false (Street)", |p| p.for_all && !p.in_us && p.known),
    ("Then nobody can tell what to do", |p| p.some && !p.known),
    ("I needn't be one who argues, or acts (Enoch)", |p| p.in_us),
    ("What does it mean inside an \"if\"? (Geach)", |p| !p.says),
    ("Then two who disagree don't contradict each other", |p| !p.says || (p.some && !p.for_all)),
    ("Then there is no reason to believe it either (Cuneo)", |p| p.says && !p.some),
    ("Then nothing whatever is wrong", |p| p.says && !p.some),
];

/// One thing, had by the first and wanted by the second. Each may need it to live. A rule gives it, in each of the four cases, to the first (0), to the second (1), or says nothing (2) and lets either have it.
/// The cases: nobody needs it, the first does, the second does, both do.
type Rule = [u8; 4];

fn rules() -> Vec<Rule> {
    (0..81u32).map(|c| [0, 1, 2, 3].map(|i| (c / 3u32.pow(i) % 3) as u8)).collect()
}

fn dies_beside(r: &Rule) -> bool {
    r[1] != 0 || r[2] != 1
}

fn loses(r: &Rule) -> bool {
    r.iter().any(|v| *v != 0)
}

/// What a rule brings about in some case, or lets happen where it says nothing.
const COMPLAINTS: [(&str, fn(&Rule) -> bool); 7] = [
    ("Somebody goes without what it wants", |r| r.iter().all(|v| *v <= 2)),
    ("Somebody dies, where both need the one thing there is", |r| r[3] <= 2),
    ("Somebody dies beside what another could spare", dies_beside),
    ("Somebody loses what it had, though nobody did anything", loses),
    ("One of the two before", |r| dies_beside(r) || loses(r)),
    ("Its answer turns on what somebody lacks", |r| r.iter().any(|v| *v != r[0])),
    ("It says nothing in some case", |r| r.contains(&2)),
];

pub fn report() -> String {
    let all = positions();
    let mut names: Vec<&str> = vec![];
    for p in &all {
        if !names.contains(&p.name()) {
            names.push(p.name());
        }
    }
    let mut o = format!("What moral claims may be: {} places to stand, of {} sorts\n\n", all.len(), names.len());
    for (i, n) in names.iter().enumerate() {
        o += &format!("  {} {n}\n", (b'A' + i as u8) as char);
    }
    // a capital if it hits all of that sort, a small letter if only those by which one can, or can't, come to know
    let shape = |hits: Hits| -> String {
        let one = |(i, n): (usize, &&str)| {
            let of: Vec<_> = all.iter().filter(|p| p.name() == *n).collect();
            match of.iter().filter(|p| hits(p)).count() {
                0 => '-',
                k if k == of.len() => (b'A' + i as u8) as char,
                _ => (b'a' + i as u8) as char,
            }
        };
        names.iter().enumerate().map(one).collect()
    };
    o += "\nWhom each criticism hits (a small letter: only some of that sort):\n";
    for (name, hits) in CRITICISMS {
        o += &format!("  {}  {name}{}\n", shape(hits), if all.iter().all(hits) { ": prefers none" } else { "" });
    }
    let common = CRITICISMS.iter().filter(|c| all.iter().all(c.1)).count();
    let but_none = CRITICISMS.iter().filter(|c| all.iter().all(|p| c.1(p) != (p.says && !p.some))).count();
    let free = all.iter().filter(|p| CRITICISMS.iter().filter(|c| c.1(p)).count() == common).count();
    o += &format!("\n  hit all: {common}; hit all but nihilism: {but_none}; places that only the common ones hit: {free}\n");
    let rules = rules();
    o += &format!("\nWho gets one thing that two want: {} rules, among them the one that says nothing at all\n\nOf how many each complaint is true:\n", rules.len());
    for (name, hits) in COMPLAINTS {
        let n = rules.iter().filter(|r| hits(r)).count();
        o += &format!("  {n:>2}  {name}{}\n", if n == rules.len() { ": prefers none" } else { "" });
    }
    o
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_course_of_answers_ends_at_one_place() {
        let all = positions();
        assert_eq!(all.len(), 10);
        // nothing is answered that wasn't asked
        assert!(all.iter().all(|p| (p.says || !p.some) && (p.some || (!p.for_all && !p.known)) && (p.for_all || (!p.in_us && !p.natural)) && !(p.in_us && p.natural)));
    }

    #[test]
    fn what_hits_all_never_changes_a_comparison() {
        let all = positions();
        for (p, q) in all.iter().flat_map(|p| all.iter().map(move |q| (p, q))) {
            let no_worse = CRITICISMS.iter().all(|c| !c.1(p) || c.1(q));
            assert_eq!(no_worse, CRITICISMS.iter().filter(|c| !all.iter().all(c.1)).all(|c| !c.1(p) || c.1(q)));
        }
    }

    #[test]
    fn title_and_need_first_each_escape_what_hits_the_other() {
        let (title, need) = ([0, 0, 0, 0], [0, 0, 1, 0]);
        assert!(dies_beside(&title) && !loses(&title));
        assert!(!dies_beside(&need) && loses(&need));
    }

    #[test]
    fn common_md_shows_the_report() {
        assert!(include_str!("../common.md").contains(&report()), "common.md doesn't hold the current report");
    }
}
