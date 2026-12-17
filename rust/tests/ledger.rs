//! The premise ledger's premise column names only what is defined: a premise of docs/premises.md §1 (R, C, F,
//! D), an engine rule or world assumption of docs/kernel.md (W, E, K, J, A), or a result (#n). A bare number
//! is a result written without its `#`; an id defined nowhere is a typo or a row naming something that isn't
//! a premise (review d: #52 listed AV4, a literature row).

use std::collections::BTreeSet;

fn read(path: &str) -> String {
    std::fs::read_to_string(format!("{}/../{path}", env!("CARGO_MANIFEST_DIR"))).unwrap()
}

/// The tokens of a text: maximal runs of letters, digits and primes, each with the character before it.
fn tokens(s: &str) -> Vec<(Option<char>, String)> {
    let mut out = vec![];
    let mut cur = String::new();
    let mut before = None;
    let mut prev = None;
    for c in s.chars() {
        if c.is_alphanumeric() || matches!(c, '′' | '″' | '‴') {
            if cur.is_empty() {
                before = prev;
            }
            cur.push(c);
        } else if !cur.is_empty() {
            out.push((before, std::mem::take(&mut cur)));
        }
        prev = Some(c);
    }
    if !cur.is_empty() {
        out.push((before, cur));
    }
    out
}

/// An id: one capital letter, then digits, then primes.
fn is_id(t: &str) -> bool {
    let mut cs = t.chars();
    cs.next().is_some_and(|c| c.is_ascii_uppercase()) && {
        let rest: String = cs.collect();
        let digits = rest.trim_end_matches(['′', '″', '‴']);
        !digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit())
    }
}

#[test]
fn premise_columns_name_defined_premises() {
    let ledger = read("docs/premises.md");
    let kernel = read("docs/kernel.md");
    let results: Vec<Vec<&str>> = ledger.lines().filter(|l| l.starts_with("| ") && l[2..].starts_with(|c: char| c.is_ascii_digit())).map(|l| l.split(" | ").collect()).collect();
    let n = results.len();
    // premises defined in §1: the first cell of a table row before §2
    let s1 = &ledger[..ledger.find("## 2. Results").unwrap()];
    let defined: BTreeSet<String> = s1.lines().filter_map(|l| l.strip_prefix("| ")).map(|l| l.split(" | ").next().unwrap().to_string()).filter(|t| is_id(t)).collect();
    let kernel_ids: BTreeSet<String> = tokens(&kernel).into_iter().map(|(_, t)| t).filter(|t| is_id(t)).collect();
    let mut bad = vec![];
    for row in &results {
        assert!(row.len() >= 5, "row {} spans lines or lacks columns", row[0]);
        let id = row[0].trim_start_matches("| ");
        for (before, t) in tokens(row[2]) {
            if t.chars().all(|c| c.is_ascii_digit()) {
                let k: usize = t.parse().unwrap();
                if before != Some('#') {
                    bad.push(format!("#{id}: bare number {t} (a result needs its #)"));
                } else if k == 0 || k > n {
                    bad.push(format!("#{id}: no result #{t}"));
                }
            } else if t.len() > 2 && t.chars().take_while(|c| c.is_ascii_uppercase()).count() >= 2 && is_id(&t[t.chars().take_while(|c| c.is_ascii_uppercase()).count() - 1..]) {
                bad.push(format!("#{id}: {t} is a literature row, not a premise"));
            } else if is_id(&t) {
                let first = t.chars().next().unwrap();
                let ok = match first {
                    'R' | 'C' | 'F' | 'D' => defined.contains(&t),
                    'W' | 'E' | 'K' | 'J' | 'A' => kernel_ids.contains(&t),
                    _ => false,
                };
                if !ok {
                    bad.push(format!("#{id}: {t} is defined nowhere a premise can be"));
                }
            }
        }
    }
    assert!(results.len() >= 58, "{} results", results.len());
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// The number after which `phrase` follows in `text`, e.g. 248 in "248 theorems".
fn number_before(text: &str, phrase: &str) -> usize {
    let i = text.find(phrase).unwrap_or_else(|| panic!("README lacks {phrase:?}"));
    let head = text[..i].trim_end();
    let digits: String = head.chars().rev().take_while(|c| c.is_ascii_digit()).collect::<Vec<_>>().into_iter().rev().collect();
    digits.parse().unwrap_or_else(|_| panic!("no number before {phrase:?}"))
}

/// README's counts are the sources' own: theorems in the Lean file, results in the ledger, and claims and
/// sources in the literature file (up to its list of sources not yet read).
#[test]
fn readme_counts_match_sources() {
    let readme = read("README.md");
    let lean = read("lean/Justify.lean");
    let theorems = lean.lines().filter(|l| l.starts_with("theorem ") || l.starts_with("private theorem ")).count();
    let ledger = read("docs/premises.md");
    let results = ledger.lines().filter(|l| l.starts_with("| ") && l[2..].starts_with(|c: char| c.is_ascii_digit())).count();
    let lit = read("docs/literature.md");
    let read_part = &lit[..lit.find("## Not yet read").unwrap()];
    let claims = lit
        .lines()
        .filter(|l| l.strip_prefix("| ").and_then(|r| r.split(" |").next()).is_some_and(|id| id.len() > 1 && id.starts_with(|c: char| c.is_ascii_uppercase()) && id.chars().skip_while(|c| c.is_ascii_uppercase()).all(|c| c.is_ascii_digit()) && id.chars().any(|c| c.is_ascii_digit())))
        .count();
    let sources = read_part.lines().filter(|l| l.starts_with("## ")).count();
    assert_eq!(number_before(&readme, " theorems in the"), theorems, "theorems");
    assert_eq!(number_before(&readme, " results, each listing"), results, "results");
    assert_eq!(number_before(&readme, " published claims"), claims, "claims");
    assert_eq!(number_before(&readme, " sources ("), sources, "sources");
}
