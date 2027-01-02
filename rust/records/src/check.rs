//! What has to hold of the records together. `all` gives every fault in words, and should give none.

use crate::{decisions, premises, result, results, Id, Result};
use std::collections::BTreeSet;

/// From this result on, whoever amends one says of every older result that names it whether it still stands.
/// For those before, `ae records reread` lists what nobody has gone through: it was found with #546 that one of them no longer stood.
pub const READ_AGAIN_SINCE: u32 = 550;

/// The results that name one of those that `r` amends, and that it says nothing about.
pub fn unread(r: &Result) -> Vec<u32> {
    // a later result that changed the same one, and was gone through, was read with this change in it
    let spoken = |k: u32, a: u32| results().any(|l| l.n >= r.n && l.amends.contains(&a) && (l.amends.contains(&k) || l.stand.contains(&k) || l.gloss.iter().any(|g| g.0 == k)));
    results().filter(|k| k.n < r.n && r.amends.iter().any(|a| k.n != *a && k.names(*a) && !spoken(k.n, *a))).map(|k| k.n).collect()
}

/// The numbers after a `#` in a text, with "#3–#5" as all three.
pub fn numbers(text: &str) -> BTreeSet<u32> {
    let mut all = BTreeSet::new();
    let mut from = None;
    for part in text.split('#').skip(1) {
        let digits = &part[..part.bytes().take_while(u8::is_ascii_digit).count()];
        let Ok(n) = digits.parse::<u32>() else { continue };
        all.extend(from.unwrap_or(n)..=n);
        from = (part[digits.len()..] == *"–").then_some(n);
    }
    all
}

/// The premises that a text names, with "R1–R5" as all five.
pub fn ids(text: &str) -> BTreeSet<Id> {
    let mut all = BTreeSet::new();
    let word = |c: char| c.is_alphanumeric() || matches!(c, '′' | '″' | '‴' | '#');
    let mut from: Option<(Id, bool)> = None;
    let mut rest = text;
    while let Some(i) = rest.find(word) {
        let between = &rest[..i];
        rest = &rest[i..];
        let end = rest.find(|c| !word(c)).unwrap_or(rest.len());
        let id = Id::EACH.iter().copied().find(|p| p.printed() == &rest[..end]);
        if let Some(id) = id {
            match from {
                // the readings with a prime stand beside the one they rival, and a range doesn't take them in
                Some((first, true)) if between == "–" => all.extend(Id::EACH.iter().copied().filter(|p| *p > first && *p < id && p.printed().is_ascii())),
                _ => {}
            }
            all.insert(id);
        }
        from = id.map(|id| (id, true));
        rest = &rest[end..];
    }
    all
}

/// The namespaces in which the proofs of a result are said to be: many theorems have the same last name.
pub fn spaces(r: &Result) -> Vec<&'static str> {
    r.shown.split('`').skip(1).step_by(2).filter(|s| s.starts_with("AE.")).collect()
}

/// Everything that is proved or defined in the Lean file, with its namespace.
pub fn proved(lean: &str) -> BTreeSet<String> {
    let mut at: Vec<&str> = vec![];
    let mut all = BTreeSet::new();
    for line in lean.lines() {
        let mut words = line.split_whitespace().skip_while(|w| matches!(*w, "private" | "noncomputable" | "protected") || w.starts_with("@["));
        match (words.next(), words.next()) {
            (Some("namespace"), Some(n)) => at.push(n),
            (Some("section"), _) => at.push(""),
            (Some("end"), _) => {
                at.pop();
            }
            (Some("theorem" | "def" | "abbrev" | "structure" | "inductive" | "instance" | "lemma"), Some(n)) => {
                let name = n.split([':', '(', '{', '[']).next().unwrap_or(n);
                all.insert(at.iter().filter(|s| !s.is_empty()).chain([&name]).copied().collect::<Vec<_>>().join("."));
            }
            _ => {}
        }
    }
    all
}

pub fn all(lean: &str, full_texts: &dyn Fn(&str) -> Option<String>) -> Vec<String> {
    let proved = proved(lean);
    let mut bad = vec![];
    bad.extend(unclaimed());
    bad.extend(elsewhere());
    bad.extend(crate::grounds::faults());
    bad.extend(crate::model::faults(&proved.iter().filter_map(|p| p.rsplit('.').next()).collect()));
    let last = results().count() as u32;
    for (i, r) in results().enumerate() {
        let n = r.n;
        if n != i as u32 + 1 {
            bad.push(format!("#{n} stands where #{} should", i + 1));
        }
        for k in r.on.iter().chain(r.see).chain(r.amends).chain(r.stand).chain(r.gloss.iter().map(|g| &g.0)) {
            if *k == 0 || *k > last {
                bad.push(format!("#{n} names #{k}, which there isn't"));
            }
        }
        if crate::ask::without(None, Some(n)).contains_key(&n) {
            bad.push(format!("#{n} takes as given what takes #{n} as given"));
        }
        bad.extend(r.amends.iter().filter(|k| **k >= n).map(|k| format!("#{n} amends #{k}, which is later")));
        let set = |ns: &[u32]| ns.iter().copied().collect::<BTreeSet<_>>();
        if !r.rests_in.is_empty() && (ids(r.rests_in) != r.rests.iter().copied().collect() || numbers(r.rests_in) != set(r.on)) {
            bad.push(format!("#{n}: `rests_in` names other premises or results than `rests` and `on`: {:?} {:?}", ids(r.rests_in), numbers(r.rests_in)));
        }
        if !r.see_in.is_empty() && numbers(r.see_in) != set(r.see) {
            bad.push(format!("#{n}: `see_in` names other results than `see`"));
        }
        if numbers(r.also).iter().next().is_some() && r.see_in.is_empty() {
            bad.push(format!("#{n}: a result named in `also` belongs into `see`"));
        }
        for name in r.lean {
            let within = |space: &str| proved.contains(&format!("{space}.{name}"));
            // in a namespace that the record names, or in the core; else there may be just one of that name; or it is a namespace itself
            let there = within("AE") || spaces(r).iter().any(|s| within(s)) || proved.iter().filter(|p| p.ends_with(&format!(".{name}"))).count() == 1 || proved.iter().any(|p| p.starts_with(&format!("{name}.")));
            if !there {
                bad.push(format!("#{n} is said to be shown by `{name}`, and in {:?} in Lean there is none, or elsewhere more than one", spaces(r)));
            }
        }
        if !r.full.is_empty() {
            match full_texts(r.full) {
                None => bad.push(format!("#{n}: no docs/results/{}.md", r.full)),
                Some(t) if !t.contains(&format!("<a id=\"{n}\"></a>")) => bad.push(format!("#{n} has no text in docs/results/{}.md", r.full)),
                _ => {}
            }
        }
        if n >= READ_AGAIN_SINCE && r.shown.contains("`ae ") && !crate::texts::names_limits(n) {
            bad.push(format!("#{n} has a check, and its full text doesn't say what that can't see (*Limits:*)"));
        }
        if n >= READ_AGAIN_SINCE {
            let left = unread(r);
            if !left.is_empty() {
                bad.push(format!("#{n} changed {:?}, and doesn't say whether these still stand, which name them: {left:?}. Read each, then put it in `stand`, `gloss` or `amends`", r.amends));
            }
        }
        let named: BTreeSet<u32> = results().filter(|k| k.n < n && r.amends.iter().any(|a| k.names(*a))).map(|k| k.n).collect();
        bad.extend(r.stand.iter().filter(|k| !named.contains(k)).map(|k| format!("#{n} says that #{k} stands, and it names nothing that was changed")));
    }
    let listed: BTreeSet<Id> = premises::ALL.iter().map(|p| p.id).collect();
    if listed.len() != premises::ALL.len() || listed.len() != Id::EACH.len() {
        bad.push("a premise is listed twice, or not at all".into());
    }
    let mut seen = BTreeSet::new();
    for d in decisions::ALL {
        if !seen.insert(d.of) {
            bad.push(format!("the decision #{} is there twice", d.of));
        }
        if result(d.n()).is_none() {
            bad.push(format!("the decision #{} belongs to no result", d.of));
        }
        if d.says.is_empty() != d.rival.is_empty() || d.short.is_empty() {
            bad.push(format!("the decision #{} lacks a part", d.of));
        }
        bad.extend(d.since.iter().filter(|s| s.0 <= d.n() || s.0 > last).map(|s| format!("the decision #{} can't have been changed by #{}", d.of, s.0)));
    }
    bad
}

/// Claims on results that aren't there, and results without a claim. The first sixty are older than the map: what it says of them goes by what the papers claim.
fn unclaimed() -> Vec<String> {
    let all = || crate::claims::MODEL.iter().chain(crate::claims::ENGINE).flat_map(|c| c.of.iter().map(move |n| (*n, c.says)));
    let mut bad: Vec<String> = all().filter(|(n, _)| crate::result(*n).is_none()).map(|(n, says)| format!("claims.rs: no result #{n}, in {says:?}")).collect();
    bad.extend(crate::results().filter(|r| r.n > 60 && !all().any(|(n, _)| n == r.n)).map(|r| format!("#{}: no claim on it in claims.rs", r.n)));
    bad
}

/// Every text beside the results that may name one, with where it is: the criticisms, the open questions, the literature, the decisions and the claims.
pub fn texts() -> Vec<(String, String)> {
    let mut all = vec![];
    all.extend(crate::criticisms::HOLD.iter().map(|c| (format!("criticism {}", c.n), format!("{}: {} {}", c.says, c.threatens, c.stands))));
    for answered in [crate::criticisms::ANSWERED, crate::criticisms::POINTS] {
        all.extend(answered.iter().map(|a| (format!("criticism {}, answered", a.n), format!("{}: {} {}", a.says, a.how, a.shown))));
    }
    all.extend(crate::questions::ALL.iter().map(|q| (format!("open question {:03}", q.n), format!("{}: {}", q.asks, q.stands))));
    for source in crate::literature::ALL {
        all.extend(source.said.iter().map(|s| (format!("{}, {}", s.id, source.heading), format!("{}: {}", s.says, s.stands))));
    }
    all.extend(decisions::ALL.iter().map(|d| (format!("the decision #{}", d.of), format!("{}: {} {}{}", d.short, d.says, d.rival, d.since.iter().map(|s| format!(" (#{}: {})", s.0, s.1)).collect::<String>()))));
    all
}

/// What is wrong with the criticisms, the questions, the literature and the papers that were read: something named that there isn't, twice the same, or an amendment for which nobody read the papers.
fn elsewhere() -> Vec<String> {
    use crate::{criticisms, literature, papers_read, questions};
    let mut bad = vec![];
    for (place, text) in texts() {
        bad.extend(numbers(&text).into_iter().filter(|n| result(*n).is_none()).map(|n| format!("{place}: no result #{n}")));
    }
    bad.extend(criticisms::ANSWERED.iter().chain(criticisms::POINTS).filter(|a| numbers(a.shown).is_empty()).map(|a| format!("criticism {}: {:?} is called answered, and no result is named", a.n, a.says)));
    bad.extend(questions::ALL.iter().enumerate().filter(|(i, q)| q.n as usize != i + 1).map(|(i, q)| format!("open question {} stands where {} should", q.n, i + 1)));
    let mut seen = BTreeSet::new();
    bad.extend(literature::ALL.iter().flat_map(|s| s.said).filter(|s| !seen.insert(s.id)).map(|s| format!("{} is there twice", s.id)));
    let read: BTreeSet<(u32, u32)> = papers_read::ALL.iter().flat_map(|(n, by, _)| by.iter().map(move |k| (*n, *k))).collect();
    let amended: BTreeSet<(u32, u32)> = results().flat_map(|r| r.amends.iter().map(move |n| (*n, r.n))).collect();
    bad.extend(amended.difference(&read).map(|(n, by)| format!("#{by} changed #{n}: read both papers for it, then add it to papers_read.rs")));
    bad.extend(read.difference(&amended).map(|(n, by)| format!("papers_read.rs has #{n} changed by #{by}, and the record of #{by} doesn't say so")));
    bad
}
