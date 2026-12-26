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
/// sources in the literature file (up to its list of sources not yet read). Every other document that
/// states one of these counts agrees.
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
    // Every other document that states a count states the same one ("333 theorems", "283 claims", "31
    // sources", "60 results"), so the summaries can't drift apart.
    let dir = format!("{}/..", env!("CARGO_MANIFEST_DIR"));
    let mut docs = vec![("README.md".to_string(), readme.clone())];
    for sub in ["docs", "docs/justification", "papers"] {
        for e in std::fs::read_dir(format!("{dir}/{sub}")).unwrap() {
            let p = e.unwrap().path();
            let name = format!("{sub}/{}", p.file_name().unwrap().to_string_lossy());
            if p.extension().is_some_and(|x| x == "md") && name != "docs/literature.md" {
                docs.push((name, std::fs::read_to_string(&p).unwrap()));
            }
        }
    }
    let expected = [(" theorems", theorems), (" published claims", claims), (" claims from", claims), (" sources", sources), (" results, each", results)];
    let mut bad = Vec::new();
    for (name, text) in &docs {
        for (word, n) in expected {
            for (i, _) in text.match_indices(word) {
                let digits: String = text[..i].chars().rev().take_while(|c| c.is_ascii_digit() || *c == ',').collect::<Vec<_>>().into_iter().rev().filter(|c| *c != ',').collect();
                if let Ok(k) = digits.parse::<usize>() {
                    if k != n {
                        bad.push(format!("{name}: {k}{word} (the source says {n})"));
                    }
                }
            }
        }
    }
    assert!(bad.is_empty(), "counts that disagree with their sources:\n{}", bad.join("\n"));
}

/// Names from other people's formalisations, cited as theirs: Fuenmayor and Benzmüller's Isabelle theorems,
/// and Devrim's Lean theorems (literature.md).
const EXTERNAL: [&str; 4] = ["PGC_strong", "PGC_weak", "criterion_clash", "time_turnabout"];
/// Premise ids retired and cited as such ("formerly C14").
const FORMER: [&str; 1] = ["C14"];

/// Every name the documents cite exists. A name in backticks that looks like an identifier (`counts_iff`,
/// `AE.Form.refuted`, `estimate_resampled`) occurs in the Lean file, the Rust sources or the scripts; a
/// literature row (AV12, HB3: two or three capitals and a number) is a row of docs/literature.md; a premise
/// (R, C, F or D with a number) is defined in docs/premises.md §1; and a result #n is one of its results.
#[test]
fn documents_cite_only_what_exists() {
    let dir = format!("{}/..", env!("CARGO_MANIFEST_DIR"));
    let mut code = read("lean/Justify.lean") + &read("lean/axioms.sh") + &read("reproduce.sh");
    for sub in ["rust/src", "rust/tests"] {
        for p in sources(&format!("{dir}/{sub}")) {
            code += &std::fs::read_to_string(p).unwrap();
        }
    }
    let words: BTreeSet<String> = code.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\'')).map(str::to_string).collect();
    let ledger = read("docs/premises.md");
    let n = ledger.lines().filter(|l| l.starts_with("| ") && l[2..].starts_with(|c: char| c.is_ascii_digit())).count();
    let s1 = &ledger[..ledger.find("## 2. Results").unwrap()];
    let premises: BTreeSet<String> = s1.lines().filter_map(|l| l.strip_prefix("| ")).map(|l| l.split(" | ").next().unwrap().to_string()).filter(|t| is_id(t)).collect();
    let lit = read("docs/literature.md");
    let rows: BTreeSet<String> = lit.lines().filter_map(|l| l.strip_prefix("| ")).map(|l| l.split(" |").next().unwrap().to_string()).collect();
    let mut docs: Vec<(String, String)> = vec![("README.md".into(), read("README.md"))];
    for sub in ["docs", "docs/justification"] {
        for e in std::fs::read_dir(format!("{dir}/{sub}")).unwrap() {
            let p = e.unwrap().path();
            if p.extension().is_some_and(|x| x == "md") {
                docs.push((format!("{sub}/{}", p.file_name().unwrap().to_string_lossy()), std::fs::read_to_string(&p).unwrap()));
            }
        }
    }
    let mut bad = BTreeSet::new();
    for (name, text) in &docs {
        // names in backticks: one identifier, possibly qualified, with an underscore or a dot (so a plain
        // word like `later` or a flag like `--h` isn't taken for a name)
        for (i, part) in text.split('`').enumerate() {
            if i % 2 == 1 && (part.contains('_') || part.contains('.')) && !part.contains("..") && part.split('.').all(|w| !w.is_empty() && w.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '\'') && w.starts_with(|c: char| c.is_alphabetic() || c == '_')) {
                let last = part.rsplit('.').next().unwrap();
                let file_like = part.ends_with(".md") || part.ends_with(".rs") || part.ends_with(".lean") || part.ends_with(".sh") || part.ends_with(".txt") || part.ends_with(".toml");
                if !file_like && !words.contains(last) && !EXTERNAL.contains(&last) && !part.starts_with('_') {
                    bad.insert(format!("{name}: `{part}` is in no Lean, Rust or script source"));
                }
            }
        }
        for (before, t) in tokens(text) {
            let caps = t.chars().take_while(|c| c.is_ascii_uppercase()).count();
            let rest = &t[caps..];
            let numbered = caps > 0 && !rest.is_empty() && rest.trim_end_matches(['′', '″', '‴']).chars().all(|c| c.is_ascii_digit()) && !rest.trim_end_matches(['′', '″', '‴']).is_empty();
            if !numbered {
                if before == Some('#') && t.chars().all(|c| c.is_ascii_digit()) {
                    let k: usize = t.parse().unwrap();
                    if k == 0 || k > n {
                        bad.insert(format!("{name}: no result #{t}"));
                    }
                }
                continue;
            }
            // a citation key with a year (MC2006) is not a row
            if (2..=3).contains(&caps) && rest.len() <= 2 && !rows.contains(&t) {
                bad.insert(format!("{name}: no literature row {t}"));
            } else if caps == 1 && matches!(t.chars().next(), Some('R' | 'C' | 'F' | 'D')) && !premises.contains(&t) && !FORMER.contains(&t.as_str()) {
                bad.insert(format!("{name}: no premise {t}"));
            }
        }
    }
    assert!(bad.is_empty(), "{} unresolved:\n{}", bad.len(), bad.into_iter().collect::<Vec<_>>().join("\n"));
}

/// The Rust enumeration and Lean's executable model (`AE.Exec`, a transcription of the Rust) give the same
/// verdict of the self-application test for every standard at 1 to 4 rounds. `lean/exec_table.txt` is what
/// `lean/exec_table.sh` prints from `AE.Exec.passesAll`; reproduce.sh checks it is still Lean's output.
#[test]
fn rust_and_lean_agree_on_the_test() {
    let lean = read("lean/exec_table.txt");
    let rust = ae::justify::exec_table();
    assert_eq!(rust, lean, "ae justify exec-table differs from lean/exec_table.txt");
}

/// Coupling a dialogue's body and good, as the reports do, changes nothing that matters: the test's verdicts
/// agree with the split model (Lean's structure) for every standard, and under answerability the surviving
/// norms are the same at every proposal point. `exec-table`, compared with Lean above, runs the split model.
#[test]
fn coupling_changes_nothing() {
    let cells = ae::justify::coupling_check().unwrap_or_else(|e| panic!("{e}"));
    assert!(cells > 40, "{cells}");
}

/// premises.md's table of the exemption's duration lists exactly the results whose premises name R7, R7′,
/// R7″ or R7‴.
#[test]
fn exemption_table_lists_every_result() {
    let ledger = read("docs/premises.md");
    let named: BTreeSet<String> = ledger
        .lines()
        .filter(|l| l.starts_with("| ") && l[2..].starts_with(|c: char| c.is_ascii_digit()))
        .filter(|l| l.split(" | ").nth(2).is_some_and(|c| c.contains("R7")))
        .map(|l| l[2..].split(' ').next().unwrap().to_string())
        .collect();
    let start = ledger.find("### The exemption's duration, result by result").expect("the table");
    let end = start + ledger[start..].find("\n## ").unwrap();
    let listed: BTreeSet<String> = ledger[start..end]
        .lines()
        .filter_map(|l| l.strip_prefix("| #"))
        .map(|l| l.split(' ').next().unwrap().to_string())
        .filter(|n| !n.is_empty())
        .collect();
    assert_eq!(listed, named, "the duration table and the results naming R7 differ");
}

/// A result names every premise its theorems assume. `lean/premise_map.txt` lists, from Lean itself, the
/// theorems that take a premise as a hypothesis and which (`a|b`: either name will do); every result of
/// docs/premises.md that cites one of them in its evidence column names those premises in its premise
/// column.
#[test]
fn results_name_the_premises_their_theorems_assume() {
    let map = read("lean/premise_map.txt");
    let assumed: Vec<(&str, Vec<&str>)> = map.lines().filter(|l| !l.is_empty()).map(|l| {
        let (name, ids) = l.split_once(' ').unwrap();
        (name, ids.split(", ").collect())
    }).collect();
    assert!(assumed.len() >= 5, "{map}");
    let ledger = read("docs/premises.md");
    let mut bad = vec![];
    let mut cited = 0;
    for row in ledger.lines().filter(|l| l.starts_with("| ") && l[2..].starts_with(|c: char| c.is_ascii_digit())) {
        let cols: Vec<&str> = row.split(" | ").collect();
        let names: BTreeSet<&str> = cols[3].split('`').skip(1).step_by(2).collect();
        for (thm, ids) in &assumed {
            if names.contains(thm) {
                cited += 1;
                for id in ids {
                    if !id.split('|').any(|alt| cols[2].contains(alt)) {
                        bad.push(format!("#{}: cites `{thm}`, which assumes {id}, but its premises are \"{}\"", cols[0].trim_start_matches("| "), cols[2]));
                    }
                }
            }
        }
    }
    assert!(cited >= 3, "only {cited} citations found");
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// Every Rust file under a folder, those in its subfolders too.
fn sources(dir: &str) -> Vec<std::path::PathBuf> {
    let mut out = vec![];
    for e in std::fs::read_dir(dir).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() {
            out.extend(sources(p.to_str().unwrap()));
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
    out
}

/// The simulators (`ae sim`, `ae colony`) are for showing, not proving: no module but `main` uses them (the colony
/// borrows the sim's screen), and the evidence of
/// docs/premises.md and docs/assurance.md never cites them (rust/README.md, "What carries a claim").
#[test]
fn no_claim_rests_on_the_simulator() {
    let files = sources(&format!("{}/src", env!("CARGO_MANIFEST_DIR")));
    assert!(files.iter().any(|p| p.ends_with("second/tables.rs")), "the folders in src aren't searched");
    for p in files {
        let name = p.file_name().unwrap().to_string_lossy().to_string();
        if name == "sim.rs" || name == "main.rs" || name == "lib.rs" || name.starts_with("colony") {
            continue;
        }
        let text = std::fs::read_to_string(&p).unwrap();
        assert!(!text.contains("sim::") && !text.contains("colony"), "{name} uses a simulator");
    }
    for doc in ["docs/premises.md", "docs/assurance.md"] {
        let text = read(doc);
        assert!(!text.contains("ae sim") && !text.contains("sim.rs") && !text.contains("ae colony") && !text.contains("colony.rs"), "{doc} cites a simulator");
    }
}

/// The independence table of docs/premises.md has a row for every reading R1–R38, and every row names its
/// evidence (a Lean theorem or an `ae` command in backticks), which `documents_cite_only_what_exists`
/// checks exists.
#[test]
fn every_reading_has_a_countermodel() {
    let ledger = read("docs/premises.md");
    let start = ledger.find("### Independence: what passes without each premise").expect("the table");
    let end = start + 1 + ledger[start + 1..].find("\n#").unwrap();
    let rows: Vec<&str> = ledger[start..end].lines().filter(|l| l.starts_with("| ") && !l.starts_with("| Premise") ).collect();
    let mut named = BTreeSet::new();
    for row in &rows {
        let cells: Vec<&str> = row.split(" | ").collect();
        assert!(cells.len() >= 4 && cells[cells.len() - 1].contains('`'), "a row names no evidence: {row}");
        named.insert(cells[0].trim_start_matches("| ").to_string());
    }
    for i in 1..=38 {
        assert!(named.contains(&format!("R{i}")), "R{i} has no row in the independence table");
    }
}

/// The open questions of docs/open.md are a register: every status is one of the fixed vocabulary, every
/// "open question NNN" cited in the README, the papers or the docs is a row, and a citation that calls one
/// resolved agrees with its status.
#[test]
fn open_questions_are_registered() {
    const STATUS: [&str; 4] = ["open", "partly resolved", "resolved in a submodel", "resolved"];
    let open = read("docs/open.md");
    let mut status = std::collections::BTreeMap::new();
    for l in open.lines().filter(|l| l.starts_with("| 0")) {
        let c: Vec<&str> = l.split(" | ").collect();
        assert!(STATUS.contains(&c[3]), "open question {} has status {:?}", &c[0][2..], c[3]);
        status.insert(c[0][2..].to_string(), c[3].to_string());
    }
    let mut texts = vec![read("README.md"), read("papers/strategic-rational-agency.md")];
    for dir in ["docs", "docs/justification"] {
        for e in std::fs::read_dir(format!("{}/../{dir}", env!("CARGO_MANIFEST_DIR"))).unwrap() {
            let p = e.unwrap().path();
            if p.extension().is_some_and(|x| x == "md") {
                texts.push(std::fs::read_to_string(p).unwrap());
            }
        }
    }
    for t in &texts {
        let flat = t.replace('\n', " ");
        for (i, _) in flat.match_indices("open question ") {
            let id: String = flat[i + 14..].chars().take(3).collect();
            if !id.chars().all(|c| c.is_ascii_digit()) {
                continue;
            }
            let s = status.get(&id).unwrap_or_else(|| panic!("open question {id} is cited but not in docs/open.md"));
            let after: String = flat[i + 17..].chars().take(12).collect();
            if after.starts_with(", resolved") {
                assert!(s.starts_with("resolved"), "open question {id} is cited as resolved, but its status is {s}");
            }
        }
    }
}

/// The assurance map agrees with the ledger: every Lean theorem a row of docs/assurance.md names is cited by
/// one of the results (#n) the row covers, in docs/premises.md.
#[test]
fn assurance_map_agrees_with_the_ledger() {
    let ledger = read("docs/premises.md");
    let row_of = |n: &str| -> String {
        ledger.lines().find(|l| l.starts_with(&format!("| {n} |"))).unwrap_or_else(|| panic!("result #{n} is not in the ledger")).to_string()
    };
    let map = read("docs/assurance.md");
    let mut bad = Vec::new();
    for l in map.lines().filter(|l| l.starts_with("| ") && !l.starts_with("| claim")) {
        let cells: Vec<&str> = l.split(" | ").collect();
        if cells.len() < 3 {
            continue;
        }
        let results: Vec<String> = cells[0].split('#').skip(1).map(|s| s.chars().take_while(|c| c.is_ascii_digit()).collect::<String>()).filter(|s| !s.is_empty()).collect();
        if results.is_empty() {
            continue;
        }
        let cited: String = results.iter().map(|n| row_of(n)).collect();
        for name in cells[1].split('`').skip(1).step_by(2).filter(|n| !n.contains('*') && !n.contains('.') && !n.contains(' ')) {
            if !cited.contains(&format!("`{name}`")) {
                bad.push(format!("{name} (row: {})", &cells[0][2..cells[0].len().min(60)]));
            }
        }
    }
    assert!(bad.is_empty(), "theorems the assurance map names that its results don't cite: {bad:?}");
}

/// Rust's title function and Lean's labelled title agree on every possible sequence of labelled events of two
/// robots, 1 to 3 events long: lean/labelled_table.txt is Lean's output (reproduce.sh checks it).
#[test]
fn rust_and_lean_agree_on_transfers() {
    let lean = read("lean/labelled_table.txt");
    let rust = ae::justify::labelled_table();
    assert_eq!(rust, lean, "ae justify labelled-table differs from lean/labelled_table.txt");
}

/// The combined model of wrongs (#117): Rust's own version wrongs whom Lean's does, after every short history of two
/// robots and two places: lean/union_table.txt is Lean's output (reproduce.sh checks it).
#[test]
fn rust_and_lean_agree_on_the_combined_model() {
    let (lean, rust) = (read("lean/union_table.txt"), ae::wrongs::union_table());
    for (l, r) in lean.lines().zip(rust.lines()) {
        assert_eq!(r, l, "ae justify union-table differs from lean/union_table.txt");
    }
    assert_eq!(rust.lines().count(), lean.lines().count());
}

/// docs/a-priori.md sorts every reading of premises.md §1 by who has to grant it: each stands in exactly one of its tables.
#[test]
fn a_priori_page_lists_every_reading_once() {
    let ids = |text: &str| -> Vec<String> { text.lines().filter_map(|l| l.strip_prefix("| R")).map(|l| format!("R{}", l.split(" | ").next().unwrap())).filter(|t| is_id(t)).collect() };
    let ledger = read("docs/premises.md");
    let start = ledger.find("### Readings (what arguing presupposes)").expect("the readings");
    let end = start + ledger[start..].find("### Readings that are conventions").unwrap();
    let (mut readings, mut listed) = (ids(&ledger[start..end]), ids(&read("docs/a-priori.md")));
    readings.sort();
    listed.sort();
    assert_eq!(listed, readings, "the page and the ledger's readings differ");
}
