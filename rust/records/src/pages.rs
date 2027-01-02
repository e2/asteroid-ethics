//! How the pages are printed. Each table stands in a page under a header that is found by its words; what is around it is written by hand and stays as it is.

use crate::{claims::{self, Claim}, criticisms, decision::{Use, Weight}, decisions, grounds, literature, model, papers_read, premises, questions, results, Decision, Id, Kind, Premise, Result, Standing};

fn list(ns: &[u32]) -> String {
    ns.iter().map(|n| format!("#{n}")).collect::<Vec<_>>().join(", ")
}

fn joined(parts: &[&str], by: &str) -> String {
    parts.iter().filter(|p| !p.is_empty()).copied().collect::<Vec<_>>().join(by)
}

/// A row of the ledger.
pub fn row(r: &Result) -> String {
    let title = match r.title {
        "" => String::new(),
        t if t.ends_with(['?', '!']) => format!("**{t}**"),
        t => format!("**{t}.**"),
    };
    let standing = match r.standing {
        Standing::Plain => String::new(),
        Standing::ToReview => "*Adopted by Claude, to be reviewed.*".into(),
        Standing::Reviewed => "*Adopted by Claude, reviewed December 2026.*".into(),
        Standing::ByAuthor(day) => format!("*With a decision of the author, {day}.*"),
        Standing::Confirmed(day) => format!("*Confirmed by the author, {day}.*"),
    };
    let by: Vec<u32> = r.amended_by().collect();
    let amended = if by.is_empty() { String::new() } else { format!("*Amended by {}.*", list(&by)) };
    let full = if r.full.is_empty() { String::new() } else { format!("[In full](results/{}.md#{})", r.full, r.n) };
    let rests = if r.rests_in.is_empty() { joined(&[&r.rests.iter().map(|p| p.printed()).collect::<Vec<_>>().join(", "), &list(r.on)], ", ") } else { r.rests_in.into() };
    let names: Vec<String> = r.lean.iter().map(|n| format!("`{n}`")).collect();
    let lean = if names.is_empty() { String::new() } else { format!("L {}", names.join(", ")) };
    let shown = joined(&[&lean, r.shown], if r.shown.starts_with(';') { "" } else { " " });
    let see = if r.see_in.is_empty() { joined(&[&list(r.see), r.also], "; ") } else { r.see_in.into() };
    format!("| {} | {} | {rests} | {shown} | {see} |", r.n, joined(&[&title, r.says, &standing, &amended, &full], " "))
}

fn premise_row(p: &Premise) -> String {
    let status = if p.status.is_empty() { String::new() } else { format!(" {} |", p.status) };
    format!("| {} | {} |{status}", p.id.printed(), p.says)
}

/// A row of docs/decisions.md.
pub fn decision_row(d: &Decision) -> String {
    let since: String = d.since.iter().map(|(n, what)| format!(" *(#{n}: {what})*")).collect();
    format!("| #{} | {}{since} | {} | {} |", d.of, d.says, d.rival, d.tells)
}

/// The page with other rows under the table that has this header after `from`.
pub fn with_table(page: &str, from: &str, header: &str, rows: &[String]) -> std::result::Result<String, String> {
    let start = page.find(from).ok_or(format!("no {from:?}"))?;
    let at = start + page[start..].find(header).ok_or(format!("no table {header:?} after {from:?}"))?;
    let mut ends = page[at..].match_indices('\n').map(|(i, _)| at + i + 1);
    let body = ends.nth(1).ok_or("a table without rows")?;
    let rest = page[body..].split_inclusive('\n').take_while(|l| l.starts_with('|')).map(str::len).sum::<usize>();
    Ok(format!("{}{}\n{}", &page[..body], rows.join("\n"), &page[body + rest..]))
}

/// The page with other values in a sentence of it: `said` is the sentence, with `{}` where each goes. It has to be there, and only once.
pub fn fill(page: &str, said: &str, values: &[&str]) -> std::result::Result<String, String> {
    let parts: Vec<&str> = said.split("{}").collect();
    if parts.len() != values.len() + 1 {
        return Err(format!("{} values for {said:?}", values.len()));
    }
    let Some(first) = parts.iter().position(|p| !p.is_empty()) else { return Err("a sentence without words".into()) };
    // where the sentence ends, if what stands there is it
    let ends = |from: usize| {
        let mut at = from;
        for p in &parts[first + 1..] {
            let line = page[at..].split('\n').next()?;
            at += line.find(p).filter(|&i| i < 120)? + p.len();
        }
        Some(at)
    };
    let found: Vec<(usize, usize)> = page.match_indices(parts[first]).filter_map(|(i, p)| Some((i, ends(i + p.len())?))).collect();
    let &[(mut start, end)] = found.as_slice() else { return Err(format!("{} times in the page: {said:?}", found.len())) };
    if first == 1 {
        start = page[..start].trim_end_matches(|c: char| c.is_ascii_digit()).len();
    }
    let new: String = parts.iter().zip(values.iter().chain([&""])).map(|(p, v)| format!("{p}{v}")).collect();
    Ok(format!("{}{new}{}", &page[..start], &page[end..]))
}

/// A row of docs/assurance.md. What it leaves out is what its results say.
pub fn claim_row(c: &Claim) -> String {
    let of: Vec<&Result> = c.of.iter().filter_map(|n| crate::result(*n)).collect();
    let or = |s: &str, none: &str| if s.is_empty() { none.to_string() } else { s.to_string() };
    let lean = if c.lean.is_empty() { or(&of.iter().flat_map(|r| r.lean).map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", "), "–") } else { c.lean.into() };
    let beyond = if c.beyond.is_empty() {
        let mut all: Vec<String> = vec![];
        for r in &of {
            let its = if r.rests_in.is_empty() { joined(&[&r.rests.iter().map(|p| p.printed()).collect::<Vec<_>>().join(", "), &list(r.on)], ", ") } else { r.rests_in.into() };
            for p in its.split(", ").filter(|p| !p.is_empty() && ![Id::R1, Id::R2, Id::R3].iter().any(|b| b.printed() == *p)) {
                if !all.iter().any(|a| a == p) { all.push(p.into()) }
            }
        }
        or(&all.join(", "), "none")
    } else { c.beyond.into() };
    let on = if c.of.is_empty() { String::new() } else { format!(" ({})", list(c.of)) };
    format!("| {}{on} | {lean} | {} | {} | {beyond} |", c.says, c.shown, or(c.matched, "none"))
}

fn assurance_page(old: &str) -> std::result::Result<String, String> {
    let r = claims::REPRODUCED;
    let sort = |s: &claims::Sort| format!("| {} | {} | {} | {} | {} |", s.name, s.establishes, s.over, s.against, s.blind);
    let page = with_table(old, "## What each sort of support", "| Support |", &claims::SORTS.iter().map(sort).collect::<Vec<_>>())?;
    let checked = || results::ALL.iter().flat_map(|p| p.iter()).filter(|r| r.shown.contains("`ae "));
    let (proved, both) = (results::ALL.iter().flat_map(|p| p.iter()).filter(|r| !r.lean.is_empty()).count(), checked().filter(|r| !r.lean.is_empty()).count());
    let page = fill(&page, "{} results have a theorem, {} have a count over cases, and {} have both.", &[&proved.to_string(), &checked().count().to_string(), &both.to_string()])?;
    let page = with_table(&page, "## The justification model", "| claim |", &claims::MODEL.iter().map(claim_row).collect::<Vec<_>>())?;
    let page = with_table(&page, "## The kernel engine", "| claim |", &claims::ENGINE.iter().map(claim_row).collect::<Vec<_>>())?;
    let page = fill(&page, "`./reproduce.sh --all` at commit {} ({}, Lean", &[r.commit, r.day])?;
    let page = fill(&page, "all the Lean theorems ({} then;", &[&r.theorems.to_string()])?;
    fill(&page, "It covers the results up to #{}.", &[&r.up_to.to_string()])
}

/// The pages that are printed from here, each with what makes the new one from the old.
type Print = fn(&str) -> std::result::Result<String, String>;
pub const PAGES: [(&str, Print); 14] = [
    ("docs/premises.md", premises_page),
    ("docs/assurance.md", assurance_page),
    ("docs/decisions.md", decisions_page),
    ("docs/reread.md", reread_page),
    ("docs/grounds.md", grounds_page),
    ("docs/criticisms.md", criticisms_page),
    ("docs/open.md", questions_page),
    ("docs/papers-checked.md", papers_page),
    ("docs/literature.md", literature_page),
    ("docs/core.md", core_page),
    ("docs/a-priori.md", a_priori_page),
    ("docs/rules.md", rules_page),
    ("docs/routes.md", routes_page),
    ("docs/exceptions.md", exceptions_page),
];

/// The page with other lines for those after `from` that begin so, and as many of them.
fn with_lines(page: &str, from: &str, begins: &dyn Fn(usize, &str) -> bool, new: &[String]) -> std::result::Result<String, String> {
    let start = page.find(from).ok_or(format!("no {from:?}"))?;
    let (mut out, mut k) = (page[..start].to_string(), 0);
    for line in page[start..].split_inclusive('\n') {
        if k < new.len() && begins(k, line) {
            out += &new[k];
            out.push('\n');
            k += 1;
        } else {
            out += line;
        }
    }
    if k == new.len() { Ok(out) } else { Err(format!("{k} lines after {from:?}, and not {}", new.len())) }
}

fn ids(all: &[Id]) -> String {
    all.iter().map(|p| p.printed()).collect::<Vec<_>>().join(", ")
}

fn core_page(old: &str) -> std::result::Result<String, String> {
    let sentences: Vec<String> = model::SENTENCES.iter().map(|s| format!("> **{}. {}** ({}). {}", s.n, s.name, ids(s.ledger), s.says)).collect();
    let mut page = with_lines(old, "# ", &|k, l| l.starts_with(&format!("> **{}. ", k + 1)), &sentences)?;
    for (part, from) in [(model::Part::Body, "## 3."), (model::Part::Force, "## 4."), (model::Part::Owed, "## 5.")] {
        let row = |f: &model::Follows| format!("| {} | {} | {} | {} |", f.row, f.says, f.lean.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", "), f.results);
        page = with_table(&page, from, "| | What follows", &model::FOLLOWS.iter().filter(|f| f.of == part).map(row).collect::<Vec<_>>())?;
    }
    let costs: Vec<String> = model::COSTS.iter().enumerate().map(|(i, c)| format!("{}. {c}", i + 1)).collect();
    page = with_lines(&page, "## 6.", &|k, l| l.starts_with(&format!("{}. ", k + 1)), &costs)?;
    with_table(&page, "## 7.", "| Refused |", &model::REFUSED.iter().map(|r| format!("| {} | {} | {} |", r.which, r.then, r.consistent)).collect::<Vec<_>>())
}

fn a_priori_page(old: &str) -> std::result::Result<String, String> {
    use model::Group::*;
    let mut page = old.to_string();
    for (group, from, header) in [(Claimed, "## 2.", "| | What it says | Why"), (Goods, "## 3.", "| | What it says | What"), (GoodsByTheFirstTest, "The older road", "| | What it says | What"), (Force, "## 4.", "| | What it says | What"), (Follows, "## 5.", "| | What it says | From"), (Unused, "## 6.", "| | What it says | Why")] {
        page = with_table(&page, from, header, &model::WITHOUT.iter().filter(|w| w.is == group).map(|w| format!("| {} | {} | {} |", w.id.printed(), w.says, w.then)).collect::<Vec<_>>())?;
    }
    Ok(page)
}

fn rules_page(old: &str) -> std::result::Result<String, String> {
    let page = with_table(old, "## The table", "| What is done |", &model::CONDUCT.iter().map(|c| format!("| {} | {} | {} |", c.what, c.robot, c.drone)).collect::<Vec<_>>())?;
    with_table(&page, "## The table", "| What is done to a thing |", &model::THINGS.iter().map(|(what, says)| format!("| {what} | {says} |")).collect::<Vec<_>>())
}

fn routes_page(old: &str) -> std::result::Result<String, String> {
    with_table(old, "# How far", "| | What one has", &model::STEPS.iter().enumerate().map(|(i, s)| format!("| {} | {} | {} | {} | {} |", i + 1, s.has, s.rests, s.not_yet, s.off)).collect::<Vec<_>>())
}

fn exceptions_page(old: &str) -> std::result::Result<String, String> {
    let page = with_table(old, "## What counts", "| Result |", &model::FAULTS.iter().map(|f| format!("| #{} | {} | {} | {} |", f.of, f.counts, f.kind, f.now)).collect::<Vec<_>>())?;
    with_table(&page, "## The exceptions there are", "| No. |", &model::EXCEPTIONS.iter().map(|e| format!("| {} | {} | {} | {} | {} |", e.x, e.rule, e.except, e.rests, e.kind)).collect::<Vec<_>>())
}

fn criticisms_page(old: &str) -> std::result::Result<String, String> {
    let answered = |all: &[criticisms::Answered]| all.iter().map(|a| format!("| {} | {} | {} | {} |", a.n, a.says, a.how, a.shown)).collect::<Vec<_>>();
    let page = with_table(old, "# The strongest", "| # | Criticism |", &criticisms::HOLD.iter().map(|c| format!("| {} | {} | {} | {} |", c.n, c.says, c.threatens, c.stands)).collect::<Vec<_>>())?;
    let page = with_table(&page, "### Resolved", "| # | Resolved criticism |", &answered(criticisms::ANSWERED))?;
    with_table(&page, "### Resolved", "| Of | Resolved point |", &answered(criticisms::POINTS))
}

fn questions_page(old: &str) -> std::result::Result<String, String> {
    with_table(old, "# Open questions", "| # | Question |", &questions::ALL.iter().map(|q| format!("| {:03} | {} | {} | {} | {} |", q.n, q.asks, q.kind, q.status.printed(), q.stands)).collect::<Vec<_>>())
}

fn papers_page(old: &str) -> std::result::Result<String, String> {
    use papers_read::Found::*;
    let found = |f: &papers_read::Found| match f {
        KeptUp => "kept up".to_string(),
        NotNamed => "not named there".into(),
        Corrected(what) => format!("*corrected:* {what}"),
        Said(what) => what.to_string(),
    };
    with_table(old, "# The papers", "| Result |", &papers_read::ALL.iter().map(|(n, by, f)| format!("| #{n} | {} | {} |", list(by), found(f))).collect::<Vec<_>>())
}

/// A row of docs/literature.md: a source without pages has no column for them.
pub fn said_row(s: &literature::Said) -> String {
    use literature::Kind::*;
    let kind = s.kind.iter().map(|k| match k { Beside(what) => format!("({what})"), k => format!("{k:?}") }).collect::<Vec<_>>().join("/");
    let at = if s.at.is_empty() { String::new() } else { format!(" {} |", s.at) };
    format!("| {} | {} |{at} {kind} | {} |", s.id, s.says, s.stands)
}

/// The tables of the page in their order, each under the heading that its source has here.
fn literature_page(old: &str) -> std::result::Result<String, String> {
    let mut new = String::new();
    let (mut sources, mut heading, mut lines) = (literature::ALL.iter(), "", old.split_inclusive('\n').peekable());
    while let Some(line) = lines.next() {
        new += line;
        heading = line.strip_prefix("## ").map_or(heading, str::trim_end);
        if line.starts_with("| | Claim |") {
            let source = sources.next().filter(|s| s.heading == heading).ok_or(format!("the table under {heading:?} isn't the next one in literature.rs"))?;
            new += lines.next().ok_or("a table without rows")?;
            while lines.next_if(|l| l.starts_with('|')).is_some() {}
            source.said.iter().for_each(|s| new = std::mem::take(&mut new) + &said_row(s) + "\n");
        }
    }
    match sources.next() {
        Some(s) => Err(format!("no table under {:?}", s.heading)),
        None => Ok(new),
    }
}

/// The ledger as it is printed: a line for each premise, and after a blank one a line for each result.
pub static LEDGER: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| {
    let lines = premises::ALL.iter().map(premise_row).chain([String::new()]).chain(results::ALL.iter().flat_map(|p| p.iter()).map(row));
    format!("\n{}\n", lines.collect::<Vec<_>>().join("\n"))
});

/// The decisions as they are printed, a line for each.
pub static DECISIONS: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| decisions::ALL.iter().filter(|d| !d.says.is_empty()).map(decision_row).collect::<Vec<_>>().join("\n"));

fn premises_page(old: &str) -> std::result::Result<String, String> {
    let of = |kind: Kind| premises::ALL.iter().filter(|p| p.of == kind).map(premise_row).collect::<Vec<_>>();
    let page = with_table(old, "### Readings (", "| Id |", &of(Kind::Readings))?;
    let page = with_table(&page, "### Readings that are conventions", "| Id |", &of(Kind::Conventions))?;
    let page = with_table(&page, "### Facts", "| Id |", &of(Kind::Facts))?;
    let page = with_table(&page, "### Design choices", "| Id |", &of(Kind::Design))?;
    with_table(&page, "## 2. Results", "| # |", &results::ALL.iter().flat_map(|p| p.iter()).map(row).collect::<Vec<_>>())
}

fn decisions_page(old: &str) -> std::result::Result<String, String> {
    with_table(old, "# Decisions", "| Result |", &decisions::ALL.iter().filter(|d| !d.says.is_empty()).map(decision_row).collect::<Vec<_>>())
}

fn grounds_page(old: &str) -> std::result::Result<String, String> {
    use grounds::Ground::*;
    let found: Vec<_> = grounds::ALL.iter().map(|(of, g)| (*of, g, grounds::bottom(of))).collect();
    let of_weight = |w: Weight| decisions::ALL.iter().filter(|d| d.is == Use::InUse && d.weight == w).count();
    let own = found.iter().filter(|f| matches!(f.1, Own(_))).count();
    let (clear, on_choices) = (found.iter().filter(|f| matches!(f.1, By(_)) && f.2.choices.is_empty()).count(), found.iter().filter(|f| matches!(f.1, By(_)) && !f.2.choices.is_empty()).count());
    let page = with_table(old, "# What", "| Decisions in use |", &[
        format!("| How something is worded, asked or proved | {} | no |", of_weight(Weight::Telling)),
        format!("| A convention: several answers pass, and people may agree on any | {} | no |", of_weight(Weight::Convention)),
        format!("| Follows from the premises alone | {clear} | only as far as the premises are |"),
        format!("| Follows, once some other choice is made | {on_choices} | as far as that choice is, and the premises |"),
        format!("| **A choice of its own** | **{own}** | **yes** |"),
        format!("| *Not counted above:* choices in results that nobody had called decisions | {} | yes |", grounds::HIDDEN.len()),
    ])?;
    let mut choices: Vec<(usize, &str, &str)> = found.iter().filter_map(|(of, g, _)| if let Own(other) = g { Some((found.iter().filter(|f| f.2.choices.contains(of)).count(), *of, *other)) } else { None }).collect();
    choices.extend(grounds::HIDDEN.iter().map(|(of, other)| (found.iter().filter(|f| f.2.choices.contains(of)).count(), *of, *other)));
    choices.sort_by_key(|c| std::cmp::Reverse(c.0));
    let short = |of: &str| decisions::ALL.iter().find(|d| d.of == of).map(|d| d.short).or_else(|| results::ALL.iter().flat_map(|p| p.iter()).find(|r| r.n.to_string() == of).map(|r| r.title)).unwrap_or("");
    let page = with_table(&page, "## The choices", "| Decision |", &choices.iter().map(|(n, of, other)| format!("| #{of} | {} | {other} | {n} |", short(of))).collect::<Vec<_>>())?;
    let mut premises: Vec<(usize, Id)> = Id::EACH.iter().map(|p| (found.iter().filter(|f| f.2.premises.contains(p)).count(), *p)).filter(|p| p.0 > 0).collect();
    premises.sort_by_key(|p| std::cmp::Reverse(p.0));
    let named = |p: Id| premises::ALL.iter().find(|q| q.id == p).and_then(|q| q.says.split("**").nth(1)).unwrap_or("").trim_end_matches('.').to_string();
    let page = with_table(&page, "## The premises", "| Premise |", &premises.iter().map(|(n, p)| format!("| {}, {} | {n} |", p.printed(), named(*p).to_lowercase())).collect::<Vec<_>>())?;
    let all = |v: Vec<String>| if v.is_empty() { "–".to_string() } else { v.join(", ") };
    with_table(&page, "## Every decision", "| Decision |", &found.iter().map(|(of, g, b)| {
        let by = match g { Own(_) => "*a choice of its own*".to_string(), By(older) => all(older.iter().map(|n| format!("#{n}")).collect()) };
        format!("| #{of}, {} | {by} | {} | {} |", short(of), all(b.choices.iter().map(|c| format!("#{c}")).collect()), all(b.premises.iter().map(|p| p.printed().to_string()).collect()))
    }).collect::<Vec<_>>())
}

fn reread_page(old: &str) -> std::result::Result<String, String> {
    let mut rows: Vec<(u32, String)> = results::ALL.iter().flat_map(|p| p.iter()).flat_map(|r| r.gloss.iter().map(move |(of, how)| (*of, format!("| #{of} | #{} | {how} |", r.n)))).collect();
    rows.sort();
    with_table(old, "# Read", "| Result |", &rows.into_iter().map(|r| r.1).collect::<Vec<_>>())
}

/// The first line in which two pages differ, for a test or a reader.
pub fn first_difference(old: &str, new: &str) -> Option<String> {
    if old == new {
        return None;
    }
    let (mut a, mut b) = (old.lines(), new.lines());
    for n in 1.. {
        let (x, y) = (a.next(), b.next());
        if x != y {
            let at = |l: Option<&str>| l.map_or("(the page ends)".to_string(), |l| l.to_string());
            let (x, y) = (at(x), at(y));
            let same = x.chars().zip(y.chars()).take_while(|(p, q)| p == q).count().saturating_sub(40);
            let cut = |s: &str| s.chars().skip(same).take(160).collect::<String>();
            return Some(format!("line {n}:\n  the page:    …{}\n  the records: …{}", cut(&x), cut(&y)));
        }
    }
    None
}
