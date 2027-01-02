//! docs/decisions-as-code.md, docs/priorities.md and docs/register.md, with what the program finds put in: the tables, and the sentences that quote a count. `ae records write` writes them. What is said *about* the counts is written by hand around them.

use super::*;
use ae_records::{one::{in_common, One, ALIKE, ONE}, pages::{fill, with_table}};

type Page = Result<String, String>;

/// The lines between "== name" and the next such line.
fn section(all: &[String], name: &str) -> Vec<String> {
    let head = format!("== {name}");
    all.iter().skip_while(|l| **l != head).skip(1).take_while(|l| !l.starts_with("== ")).cloned().collect()
}

/// The numbers in a line, in order.
fn numbers(line: &str) -> Vec<String> {
    line.split(|c: char| !c.is_ascii_digit()).filter(|s| !s.is_empty()).map(String::from).collect()
}

/// The cells of the row that begins with these.
fn cells(rows: &[String], first: &str) -> Result<Vec<String>, String> {
    let row = rows.iter().find_map(|r| r.strip_prefix(&format!("| {first} | "))).ok_or(format!("no row {first:?}"))?;
    Ok(row.trim_end_matches(" |").split(" | ").map(String::from).collect())
}

fn strs(v: &[String]) -> Vec<&str> {
    v.iter().map(String::as_str).collect()
}

fn decisions_as_code(old: &str) -> Page {
    let (all, _) = decided::read()?;
    let mut page = old.to_string();
    for (header, name) in [
        ("| What is at stake | against it |", "unasked"), ("| The sentence |", "sentences"), ("| The fact | asked in |", "facts"), ("| Against it | for it | it always", "pulls"),
        ("| This | only with this |", "pairs"), ("| The fact | what happens to it |", "kinds"), ("| Decision | What it asks |", "rows"),
    ] {
        page = with_table(&page, "# ", header, &section(&all, name))?;
    }
    let common = |o: &One| match &in_common(o)[..] { [] => "–".to_string(), some => some.iter().map(|p| p.printed()).collect::<Vec<_>>().join(", ") };
    page = with_table(&page, "# ", "| The rule | argued in |", &ONE.iter().map(|o| format!("| {} | {} | {} | {} |", o.says, o.of[0], o.of[1..].join(", "), common(o))).collect::<Vec<_>>())?;
    page = with_table(&page, "# ", "| Only alike |", &ALIKE.iter().map(|(of, why)| format!("| {of} | {why} |")).collect::<Vec<_>>())?;
    let cases: usize = ONE.iter().map(|o| o.of.len()).sum();
    page = fill(&page, "{} of the decisions are cases of {} rules.", &[&cases.to_string(), &ONE.len().to_string()])?;
    let (count, facts, pairs, sentences) = (section(&all, "count"), section(&all, "facts"), section(&all, "pairs"), section(&all, "sentences"));
    let (n, shapes) = (numbers(&count[0]), numbers(&count[1]));
    page = fill(&page, "There are {} questions, {} rivals, {} facts, {} scenarios.", &strs(&n))?;
    page = fill(&page, "rivals that drop facts only: {}; that bring facts in only: {}; that do both: {}; that ask the same: {}.", &strs(&shapes))?;
    page = fill(&page, "*So {} of the {} are our rule with a question or two less,*", &[&shapes[0], &n[1]])?;
    page = fill(&page, "Another {} only bring something in, and {} do both.", &[&shapes[1], &shapes[2]])?;
    let sum = |i: usize| facts.iter().map(|r| r.trim_end_matches(" |").split(" | ").nth(i).and_then(|c| c.parse::<u32>().ok()).unwrap_or(0)).sum::<u32>().to_string();
    page = fill(&page, "They drop a fact that we ask {} times, and bring one in that we don't {} times.", &[&sum(5), &sum(6)])?;
    let want = cells(&facts, decided::say(decided::F::o_wants))?;
    if want[1] != "0" {
        return Err("want decides something, and the page says that it never does".into());
    }
    page = fill(&page, "The other's want, short of losing its life or its voice, is asked about in {} decisions, and it turns none of them. In {} a rival brings it in.", &[&want[0], &want[5]])?;
    let life = cells(&sentences, "the other's life alone doesn't go against one that did nothing")?;
    page = fill(&page, "**The other's life counts against one that did nothing in {} decisions,**", &[&life[1].split(", ").count().to_string()])?;
    let (did, grave) = (decided::say(decided::F::did), decided::say(decided::F::o_grave));
    let (a, b) = (cells(&pairs, &format!("{did} | {grave}"))?, cells(&pairs, &format!("{grave} | {did}"))?);
    fill(&page, "In {} decisions its part counts only if that would happen to the other, and in {} that counts only if it had a part.", &[&a[0], &b[0]])
}

fn priorities_page(old: &str) -> Page {
    let (all, _) = priorities::read()?;
    let page = with_table(old, "# ", "| | Question |", &section(&all, "questions"))?;
    let page = with_table(&page, "# ", "| | with the first |", &section(&all, "order"))?;
    let page = with_table(&page, "# ", "| Decision | Question |", &section(&all, "otherwise"))?;
    let count = section(&all, "count");
    let page = fill(&page, "They speak in {} of {} scenarios.", &strs(&numbers(&count[0])))?;
    fill(&page, "the decisions are {} for it and {} against it.", &strs(&numbers(&count[1])))
}

fn register_page(old: &str) -> Page {
    let all = register::read()?.page;
    let mut page = old.to_string();
    for (header, name) in [
        ("| Decision | What it said |", "gone"), ("| | In a sentence |", "priorities"), ("| Decision | The fact |", "other way"), ("| Against it | for it | always", "apart"), ("| Decision | What we hold |", "register"),
    ] {
        page = with_table(&page, "# ", header, &section(&all, name).into_iter().filter(|l| l.starts_with('|')).collect::<Vec<_>>())?;
    }
    let used = section(&all, "use");
    page = fill(&page, "{} decisions: {} in use, {} not.", &strs(&numbers(&used[0])))?;
    page = fill(&page, "Of those in use {} have a row of their own beside their rivals and a check, {} a row, {} a check, and {} neither ({}).", &strs(&[numbers(&used[1]), vec![used[2].clone()]].concat()))?;
    page = fill(&page, "{} shape the model, {} are conventions, and {} say how something is told.", &strs(&numbers(&section(&all, "weights")[0])))?;
    page = fill(&page, "{} rivals turn a fact round, or bring in one that belongs to no priority; {} leave out all that some priority says there; {} do neither.", &strs(&numbers(&section(&all, "rivals")[0])))?;
    let other = section(&all, "other way");
    page = fill(&page, "a fact tells the other way only {} times,**", &[&other.iter().filter(|l| l.starts_with('|')).count().to_string()])?;
    fill(&page, "no fact shows it ({}).", &[other.last().map_or("", |l| l.trim_matches(['(', ')']))])
}

fn papers_and_code(old: &str) -> Page {
    let (rows, facts) = premises::placed()?;
    with_table(&with_table(old, "## The premises in the code", "| Premise |", &rows)?, "## The facts in the code", "| Fact |", &facts)
}

fn drop_one(old: &str) -> Page {
    with_table(old, "# What You Lose", "| | things: open", &premises::lost_with_each()?.1)
}

fn variants_page(old: &str) -> Page {
    with_table(old, "# ", "| The rival | instead of | permits", &variants::switched_on()?.1)
}

fn terms_page(old: &str) -> Page {
    with_table(old, "## Which table asks what", "| Fact |", &tables::ASKED_WHERE.iter().map(|f| format!("| {} | {} | {} | {} |", f.what, f.asked, f.not_asked, f.open)).collect::<Vec<_>>())
}

/// Each page, with what makes the new one from the old.
pub type Print = fn(&str) -> Page;
pub const PAGES: [(&str, Print); 7] = [("docs/decisions-as-code.md", decisions_as_code), ("docs/priorities.md", priorities_page), ("docs/register.md", register_page), ("docs/papers-and-code.md", papers_and_code), ("docs/drop-one.md", drop_one), ("docs/variants.md", variants_page), ("docs/terms.md", terms_page)];
