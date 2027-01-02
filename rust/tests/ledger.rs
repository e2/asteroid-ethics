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
    for sub in ["docs", "docs/justification", "docs/results", "papers"] {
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

/// The README's dashboard says how many open questions are closed and how many criticisms are fully answered, as docs/open.md and docs/criticisms.md have them.
#[test]
fn readme_dashboard_matches_sources() {
    let readme = read("README.md");
    let open = read("docs/open.md");
    let status: Vec<&str> = open.lines().filter(|l| l.starts_with("| 0")).filter_map(|l| l.split(" | ").nth(3)).collect();
    let closed = status.iter().filter(|s| s.starts_with("resolved")).count();
    let said = format!("{closed} of {} open questions", status.len());
    assert!(readme.contains(&said), "README lacks {said:?}");
    let criticisms = read("docs/criticisms.md");
    let rows = |part: &str| part.lines().filter(|l| l.strip_prefix("| ").and_then(|r| r.split(" |").next()).is_some_and(|c| !c.is_empty() && c.chars().all(|d| d.is_ascii_digit()))).count();
    let (stand, rest) = criticisms.split_once("### Resolved").expect("a table of what is resolved");
    let answered = rows(rest.split("*Points inside").next().unwrap());
    let said = format!("{answered} of {} criticisms", rows(stand) + answered);
    assert!(readme.contains(&said), "README lacks {said:?}");
}

/// Names from other people's formalisations, cited as theirs: Fuenmayor and Benzmüller's Isabelle theorems,
/// and Devrim's Lean theorems (literature.md). And two lines of lean/Small.lean that #617 speaks of and #622 took away.
const EXTERNAL: [&str; 6] = ["PGC_strong", "PGC_weak", "criterion_clash", "time_turnabout", "not_helpless", "only_stopping"];
/// Premise ids retired and cited as such ("formerly C14").
const FORMER: [&str; 1] = ["C14"];

/// Every name the documents cite exists. A name in backticks that looks like an identifier (`counts_iff`,
/// `AE.Form.refuted`, `estimate_resampled`) occurs in the Lean file, the Rust sources or the scripts; a
/// literature row (AV12, HB3: two or three capitals and a number) is a row of docs/literature.md; a premise
/// (R, C, F or D with a number) is defined in docs/premises.md §1; and a result #n is one of its results.
#[test]
fn documents_cite_only_what_exists() {
    let dir = format!("{}/..", env!("CARGO_MANIFEST_DIR"));
    let mut code = read("lean/Justify.lean") + &read("lean/Small.lean") + &read("lean/Core.lean") + &read("lean/axioms.sh") + &read("reproduce.sh");
    for sub in ["rust/src", "rust/tests", "rust/engine", "rust/justify"] {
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
    for sub in ["docs", "docs/justification", "docs/results"] {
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

/// A theorem whose premises can't all be met proves nothing (#490, #491). `lean/met.txt` lists, from Lean itself, every set of demands that some theorem supposes, with one that shows something to meet it.
#[test]
fn every_set_of_demands_can_be_met() {
    let met = read("lean/met.txt");
    let demands: Vec<&str> = met.lines().filter(|l| l.starts_with("demands ")).collect();
    assert!(demands.len() > 20, "lean/met.txt lists {} sets of demands", demands.len());
    for d in demands {
        assert!(!d.ends_with(": -"), "nothing is shown to meet {d}");
    }
}

/// A set of demands asked several times over with a shared answer may clash though each asking can be met (#494). `lean/met.txt` lists the theorems that do so; each is here with the reason why it may.
#[test]
fn no_demand_is_asked_of_each_with_one_answer() {
    let may = [
        ("AE.AskedOfEach.asked_of_each", "it shows the clash"),
        ("AE.Undo.any_doubt_stops_all", "what may be stopped is said of each thing by itself; only what might be so is shared"),
    ];
    let met = read("lean/met.txt");
    let asked: BTreeSet<&str> = met.lines().filter(|l| l.starts_with("each ") || l.starts_with("twice ")).map(|l| l.split([' ', ':']).nth(1).unwrap()).collect();
    assert_eq!(asked, may.iter().map(|m| m.0).collect(), "theorems that ask one set of demands several times over");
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

/// `lean/headlines.txt` holds what each theorem cited in the two papers and the README says. A newly cited theorem has to be added
/// (`sh lean/headlines.sh > lean/headlines.txt`); that the file is what Lean prints is checked by reproduce.sh.
#[test]
fn cited_theorems_are_pinned() {
    let lean = read("lean/Justify.lean");
    let theorems: BTreeSet<&str> = lean.lines().filter_map(|l| l.strip_prefix("theorem ")).map(|l| l.split([' ', ':', '(', '{', '[']).next().unwrap()).collect();
    let pinned = read("lean/headlines.txt");
    let pinned: BTreeSet<&str> = pinned.lines().filter_map(|l| l.strip_prefix("theorem ")).map(|l| l.split(" : ").next().unwrap().rsplit('.').next().unwrap()).collect();
    let mut cited = 0;
    for page in ["docs/paper-short.md", "docs/paper.md", "README.md"] {
        for name in read(page).split('`').skip(1).step_by(2).map(|n| n.rsplit('.').next().unwrap()).filter(|n| theorems.contains(n)) {
            cited += 1;
            assert!(pinned.contains(name), "{page} cites `{name}`, which lean/headlines.txt doesn't have");
        }
    }
    assert!(cited > 100, "only {cited} citations found");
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

/// The simulators (`ae sim`, `ae colony`) are for showing, not proving: they live with the command, which neither model depends on,
/// and the evidence of docs/premises.md and docs/assurance.md never cites them (rust/README.md, "What carries a claim"). Nor do the
/// models depend on each other: what is justified doesn't rest on what survives. The records (rust/records) are data that both may read, and depend on nothing.
#[test]
fn no_claim_rests_on_the_simulator() {
    for package in ["engine", "justify", "records"] {
        let manifest = read(&format!("rust/{package}/Cargo.toml")).replace("ae-records = { path = \"../records\" }", "");
        assert!(!manifest.contains("path ="), "{package} depends on another package of this project");
    }
    for doc in ["docs/premises.md", "docs/assurance.md"] {
        let text = read(doc);
        assert!(!text.contains("ae sim") && !text.contains("sim.rs") && !text.contains("ae colony") && !text.contains("colony.rs"), "{doc} cites a simulator");
    }
}

/// The independence table of docs/premises.md has a row for every reading R1–R39, and every row names its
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
    for i in 1..=39 {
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
    for dir in ["docs", "docs/justification", "docs/results"] {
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
            // "whether ... is open (open question NNN)" goes out of date when the question is closed
            if flat[..i].trim_end_matches('(').trim_end().ends_with("is open") {
                assert!(!s.starts_with("resolved"), "open question {id} is cited as open, but its status is {s}");
            }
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
        let results = covered(cells[0]);
        if results.is_empty() {
            continue;
        }
        let cited: String = results.iter().map(|n| row_of(&n.to_string())).collect();
        for name in cells[1].split('`').skip(1).step_by(2).filter(|n| !n.contains('*') && !n.contains('.') && !n.contains(' ')) {
            if !cited.contains(&format!("`{name}`")) {
                bad.push(format!("{name} (row: {})", &cells[0][2..cells[0].len().min(60)]));
            }
        }
    }
    assert!(bad.is_empty(), "theorems the assurance map names that its results don't cite: {bad:?}");
}

/// The results that a row of docs/assurance.md is on: those in the last brackets of its claim.
fn covered(claim: &str) -> Vec<u32> {
    let last = claim.rsplit_once('(').map_or("", |(_, last)| last.split(')').next().unwrap_or(""));
    let results: Vec<u32> = last.split('#').skip(1).filter_map(|s| s.split(|c: char| !c.is_ascii_digit()).next()?.parse().ok()).collect();
    assert!(!results.is_empty() || !claim.contains('#'), "no result in the last brackets of: {claim}");
    results
}

/// A row of docs/assurance.md names the readings and conventions that the ledger names for its results, but for
/// R1–R3, which every row there has. Left out are cells that say what isn't used (#1, #61) or name alternatives (#3, #4, #21).
#[test]
fn assurance_names_the_ledgers_premises() {
    let ledger: std::collections::BTreeMap<u32, BTreeSet<String>> = premise_columns().into_iter().collect();
    let base = premise_ids("R1, R2, R3");
    let (mut asked, mut bad) = (0, Vec::new());
    for l in read("docs/assurance.md").lines().filter(|l| l.starts_with("| ")) {
        let cells: Vec<&str> = l.trim_end_matches(" |").split(" | ").collect();
        let results = covered(cells[0]);
        if cells.len() < 5 || results.is_empty() || [1, 3, 4, 21, 61].contains(&results[0]) {
            continue;
        }
        asked += 1;
        let differ: Vec<String> = premise_ids(cells[4]).symmetric_difference(&results.iter().flat_map(|n| ledger[n].clone()).collect()).filter(|p| !base.contains(*p)).cloned().collect();
        if !differ.is_empty() {
            bad.push(format!("#{results:?}: {}", differ.join(", ")));
        }
    }
    assert!(asked > 300, "{asked} rows");
    assert!(bad.is_empty(), "premises that only one of docs/assurance.md and docs/premises.md names: {bad:#?}");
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
    let (lean, rust) = (read("lean/union_table.txt"), ae_justify::wrongs::union_table());
    for (l, r) in lean.lines().zip(rust.lines()) {
        assert_eq!(r, l, "ae justify union-table differs from lean/union_table.txt");
    }
    assert_eq!(rust.lines().count(), lean.lines().count());
}

/// The premises of the small model, said once in Rust (rust/justify/src/second/premises.rs) and once in Lean (lean/Core.lean), give the same answer in every case of the two tables:
/// lean/core_table.txt is Lean's output (reproduce.sh checks it). A line is a premise and a group of cases, so the first that differs says where to look.
#[test]
fn rust_and_lean_agree_on_the_premises() {
    let (lean, rust) = (read("lean/core_table.txt"), ae_justify::second::core_table());
    let differ: Vec<String> = lean.lines().zip(rust.lines()).filter(|(l, r)| l != r).map(|(l, r)| format!("Lean {l}, Rust {r}")).collect();
    assert!(differ.is_empty(), "a premise was changed in one place only (yes, no, sum):\n{}", differ.join("\n"));
    assert_eq!(rust.lines().count(), lean.lines().count());
}

/// lean/Small.lean stands by itself: it imports nothing, leaves nothing unproved, and prints the axioms of each theorem that its head names (reproduce.sh runs it).
#[test]
fn the_small_file_stands_by_itself() {
    let small = read("lean/Small.lean");
    for word in ["sorry", "native_decide", "\nimport ", "\naxiom ", "set_option"] {
        assert!(!small.contains(word), "lean/Small.lean has `{}`", word.trim());
    }
    let (head, body) = small.split_once("namespace Small").unwrap();
    let mut named = 0;
    for name in head.lines().filter(|l| l.starts_with("| ")).flat_map(|l| l.split('`').skip(1).step_by(2)).filter(|n| n.contains('_') || *n == "title") {
        named += 1;
        assert!(body.contains(&format!("theorem {name} ")), "lean/Small.lean names `{name}` at its head and doesn't prove it");
        assert!(name == "hears_everyone" || body.contains(&format!("#print axioms Small.{name}\n")), "lean/Small.lean doesn't print the axioms of `{name}`");
    }
    assert!(named >= 10, "{named}");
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

/// Every claim of the literature has an id of its own, so that a reference to one can't mean another.
#[test]
fn claim_ids_are_unique() {
    let lit = read("docs/literature.md");
    let mut seen = std::collections::BTreeSet::new();
    let twice: Vec<&str> = lit
        .lines()
        .filter_map(|l| l.strip_prefix("| ")?.split(" |").next())
        .filter(|id| id.len() > 1 && id.starts_with(|c: char| c.is_ascii_uppercase()) && id.trim_start_matches(|c: char| c.is_ascii_uppercase()).parse::<u32>().is_ok())
        .filter(|id| !seen.insert(id.to_string()))
        .collect();
    assert!(seen.len() > 700, "{} ids", seen.len());
    assert!(twice.is_empty(), "used twice: {twice:?}");
}

/// The premises and conventions that a text names.
fn premise_ids(s: &str) -> BTreeSet<String> {
    s.split(|c: char| !(c.is_alphanumeric() || "′″‴".contains(c)))
        .filter(|w| w.starts_with(['R', 'C']) && w[1..].starts_with(|c: char| c.is_ascii_digit()))
        .map(String::from)
        .collect()
}

/// Every result's number and what its premise column names; "R1–R5" names all five.
fn premise_columns() -> Vec<(u32, BTreeSet<String>)> {
    read("docs/premises.md")
        .lines()
        .filter_map(|l| Some((l.strip_prefix("| ")?.split(' ').next()?.parse().ok()?, l.split(" | ").nth(2)?.to_string())))
        .map(|(n, col): (u32, String)| {
            let mut all = premise_ids(&col);
            for (a, b) in col.match_indices('–').map(|(i, d)| (&col[..i], &col[i + d.len()..])) {
                let from = a.rsplit('R').next().and_then(|n| n.parse::<u32>().ok());
                let to = b.strip_prefix('R').and_then(|n| n.split(|c: char| !c.is_ascii_digit()).next()?.parse::<u32>().ok());
                if let (Some(from), Some(to)) = (from, to) {
                    all.extend((from..=to).map(|i| format!("R{i}")));
                }
            }
            (n, all)
        })
        .collect()
}

/// The rows of the tables between two headings of docs/simplify.md, without their heads.
fn simplify_table(from: &str, to: &str) -> Vec<Vec<String>> {
    let page = read("docs/simplify.md");
    let part = page.split(from).nth(1).unwrap().split(to).next().unwrap();
    part.lines().filter(|l| l.starts_with("| ")).skip(1).map(|l| l.trim_matches('|').split('|').map(|c| c.trim().to_string()).collect()).collect()
}

/// What is given with some premises, by docs/simplify.md: what follows in full, and if `partly` what follows for the uses it has here.
fn given_with(held: &BTreeSet<String>, partly: bool) -> BTreeSet<String> {
    let follows: Vec<_> = simplify_table("## 2.", "## 3.").iter().map(|r| (r[0].clone(), premise_ids(&r[1]), r[2].starts_with("in full"))).collect();
    assert!(follows.len() > 10);
    let mut all = held.clone();
    while let Some((new, ..)) = follows.iter().find(|(p, from, full)| (*full || partly) && !all.contains(p) && from.is_subset(&all)) {
        all.insert(new.clone());
    }
    all
}

/// docs/simplify.md says how many results each set of premises carries. Counted here from the ledger's premise column and the page's own table of what follows.
#[test]
fn simplify_counts_match_the_ledger() {
    let results = premise_columns();
    let count = |held: &BTreeSet<String>, partly: bool| {
        let all = given_with(held, partly);
        results.iter().filter(|r| r.1.is_subset(&all)).count().to_string()
    };
    let mut held = BTreeSet::new();
    let (mut said, mut counted) = (vec![], vec![]);
    for r in simplify_table("## 1.", "## 2.") {
        held.extend(premise_ids(&r[1]));
        said.push((r[2].clone(), r[3].clone()));
        counted.push((count(&held, false), count(&held, true)));
    }
    assert_eq!(said, counted, "docs/simplify.md, table 1");
    // the sentence that the page opens with: the twelve are the first three rows
    let opening = format!("Twelve carry {} of the {} results", counted[2].1, results.len());
    assert!(read("docs/simplify.md").contains(&opening), "docs/simplify.md should open with \"{opening}\"");
}

/// The small model cites only results that use none but its own premises, or what follows from them, and only theorems that there are.
#[test]
fn the_small_model_uses_only_its_premises() {
    let page = read("docs/core.md");
    let part = |from: &str, to: &str| page.split(from).nth(1).unwrap().split(to).next().unwrap().to_string();
    let mut held = premise_ids(&part("## 2.", "## 3."));
    held.remove("R28"); // the tenth sentence follows from the others, but for a decision (#558)
    let first: BTreeSet<String> = simplify_table("## 1.", "## 2.").iter().take(3).flat_map(|r| premise_ids(&r[1])).collect();
    assert_eq!(held, first, "the premises of docs/core.md are the first twelve of docs/simplify.md");
    let given = given_with(&held, true);
    let columns: std::collections::BTreeMap<_, _> = premise_columns().into_iter().collect();
    let mut cited = 0;
    for n in part("## 3.", "## 6.").split('#').skip(1).filter_map(|w| w.split(|c: char| !c.is_ascii_digit()).next()?.parse::<u32>().ok()) {
        cited += 1;
        let more: Vec<_> = columns[&n].difference(&given).collect();
        assert!(more.is_empty(), "docs/core.md cites #{n}, which uses {more:?} too");
    }
    assert!(cited > 25, "only {cited} results cited");
    let lean = read("lean/Justify.lean");
    let theorems: BTreeSet<&str> = lean.lines().filter_map(|l| l.strip_prefix("theorem ")).map(|l| l.split([' ', ':', '(', '{', '[']).next().unwrap()).collect();
    for name in page.split('`').skip(1).step_by(2).filter(|n| n.contains('_') && n.chars().all(|c| c.is_ascii_lowercase() || c == '_')) {
        assert!(theorems.contains(name), "docs/core.md cites `{name}`, which isn't a theorem");
    }
}

/// Wherever the papers say what the rules of force come to, they print the same six questions (#404).
#[test]
fn the_papers_print_six_questions() {
    let start = "Is there something to stop, or to save?";
    let mut seen = vec![];
    for page in ["docs/paper-short.md", "docs/paper.md"] {
        let text = read(page);
        assert!(!text.contains("five questions"), "{page} still has five");
        assert_eq!(text.matches("six questions. ").count() + text.matches("six questions (").count(), text.matches(start).count(), "{page}");
        seen.extend(text.split(start).skip(1).map(|t| t.split_inclusive('?').take(5).collect::<String>()));
    }
    assert!(seen.len() >= 3 && seen.iter().all(|s| *s == seen[0]), "{seen:#?}");
}

/// Every result that was amended later stands in docs/papers-checked.md with each result that amended it: whoever adds a row there has read the papers for it.
#[test]
fn the_papers_were_read_after_each_amendment() {
    let number = |s: &str| s.chars().take_while(char::is_ascii_digit).collect::<String>().parse::<u32>().ok();
    let mut texts: Vec<(u32, String)> = read("docs/premises.md").lines().filter_map(|l| Some((number(l.strip_prefix("| ")?)?, l.to_string()))).collect();
    for entry in std::fs::read_dir(format!("{}/../docs/results", env!("CARGO_MANIFEST_DIR"))).expect("the results") {
        let text = std::fs::read_to_string(entry.expect("a file").path()).expect("text");
        texts.extend(text.split("\n## #").skip(1).filter_map(|s| Some((number(s)?, s.split("\n<a id").next()?.to_string()))));
    }
    let mut amended = std::collections::BTreeSet::new();
    for (n, text) in &texts {
        for word in ["mended", "orrected", "arrowed"] {
            for after in text.split(word).skip(1).filter(|after| !after.starts_with(')')) {
                let Some(at) = after.char_indices().take(14).find(|c| c.1 == '#').map(|c| c.0) else { continue };
                for by in after[at..].split(", ").map_while(|s| s.strip_prefix('#')) {
                    let by_whom = number(by);
                    amended.extend(by_whom.filter(|k| k > n).map(|k| (*n, k)));
                    if by.chars().any(|c| !c.is_ascii_digit()) {
                        break;
                    }
                }
            }
        }
    }
    let page = read("docs/papers-checked.md");
    let read_for: std::collections::BTreeSet<(u32, u32)> = (page.lines().filter_map(|l| l.strip_prefix("| #")))
        .flat_map(|l| {
            let n = number(l).expect("a result");
            l.split(" | ").nth(1).expect("what amended it").split(", ").filter_map(|k| number(k.trim_start_matches('#'))).map(move |k| (n, k)).collect::<Vec<_>>()
        })
        .collect();
    assert!(amended.len() > 80, "{}", amended.len());
    assert_eq!(amended.difference(&read_for).collect::<Vec<_>>(), Vec::<&(u32, u32)>::new(), "read both papers, docs/criticisms.md and the table in docs/justification.md for these, then add them to docs/papers-checked.md");
    assert_eq!(read_for.difference(&amended).collect::<Vec<_>>(), Vec::<&(u32, u32)>::new(), "no longer in the ledger");
}

/// Both papers print the same premises, word for word (#403).
#[test]
fn both_papers_print_the_same_premises() {
    let (short, full) = (read("docs/paper-short.md"), read("docs/paper.md"));
    let printed: Vec<&str> = short.lines().filter_map(|l| l.strip_prefix("> (P")).filter_map(|l| l.split_once(") ")).map(|l| l.1.trim_end_matches('.')).collect();
    assert_eq!(printed.len(), 6, "P1 to P5 and P3′: {printed:?}");
    for p in printed {
        assert!(full.contains(p), "docs/paper.md doesn't print: {p}");
    }
}

/// The six questions on conduct are on the page as the checker has them, where they are asked of every situation (#396).
#[test]
fn the_page_has_the_six_questions() {
    let page = read("docs/rules.md");
    for (i, q) in ae_justify::second::SIX.iter().enumerate() {
        assert!(page.lines().any(|l| l == format!("{}. {q}", i + 1)), "docs/rules.md doesn't have question {} as rust/justify/src/second/tables.rs has it", i + 1);
    }
}

/// docs/criticisms.md says of each verdict what the program says of it, and nothing more, so that the page can't go on criticising (or defending) what the model gave up.
#[test]
fn the_criticisms_say_what_the_program_says() {
    let page = read("docs/criticisms.md");
    let given = ae_justify::second::verdicts();
    let lines: Vec<String> = given.iter().map(|(n, what, may)| format!("| {n} | {what} | {} |", if *may { "yes" } else { "**no**" })).collect();
    let printed: Vec<&str> = page.split("| # | May somebody | The program says |\n").nth(1).expect("the table of verdicts").lines().skip(1).take_while(|l| l.starts_with('|')).collect();
    assert_eq!(printed, lines, "docs/criticisms.md and rust/justify/src/second/verdicts.rs differ");
}

/// Every criticism stands in one table, what still holds or what is resolved, and has its section. Whatever is called resolved names a result that `ae justify second` checks.
#[test]
fn every_criticism_is_in_one_table() {
    let page = read("docs/criticisms.md");
    let golden = read("rust/justify/tests/golden/justify_second.txt");
    let rows = |head: &str| -> Vec<Vec<String>> {
        let table = page.split(head).nth(1).unwrap_or_else(|| panic!("no table {head}"));
        table.lines().skip(2).take_while(|l| l.starts_with('|')).map(|l| l.trim_matches('|').split(" | ").map(|c| c.trim().to_string()).collect()).collect()
    };
    let (open, resolved, points) = (rows("| # | Criticism | What it threatens | Standing |"), rows("| # | Resolved criticism | How | Shown by |"), rows("| Of | Resolved point | How | Shown by |"));
    let mut numbers: Vec<u32> = open.iter().chain(&resolved).map(|r| r[0].parse().expect("a number")).collect();
    numbers.sort_unstable();
    assert_eq!(numbers, (1..=12).collect::<Vec<_>>(), "each criticism once");
    for n in &numbers {
        assert_eq!(page.lines().filter(|l| l.starts_with(&format!("### {n}. "))).count(), 1, "one section for {n}");
    }
    for r in resolved.iter().chain(&points) {
        let checked = r[3].split('#').skip(1).map(|s| s.chars().take_while(char::is_ascii_digit).collect::<String>()).any(|n| golden.lines().any(|l| l.contains(&format!("#{n} "))));
        assert!(checked, "called resolved, and no check in `ae justify second` is named: {r:?}");
    }
}

/// A decision that a later result amended says so in its own row, so that nobody confirms or reverses a sentence that no longer stands
/// by itself (as the row of #348 did, until a review of 28 December 2026).
#[test]
fn decisions_name_what_amended_them() {
    let number = |s: &str| s.chars().take_while(char::is_ascii_digit).collect::<String>();
    let mut amended: std::collections::BTreeMap<String, Vec<String>> = Default::default();
    for row in read("docs/premises.md").lines().filter(|l| l.starts_with("| ") && l[2..].starts_with(|c: char| c.is_ascii_digit())) {
        if let Some(by) = row.split("*Amended by ").nth(1).and_then(|r| r.split('*').next()) {
            amended.insert(number(&row[2..]), by.split('#').skip(1).map(number).collect());
        }
    }
    let decisions = read("docs/decisions.md");
    let sorted = decisions.split("## The rows by the rule").nth(1).expect("the rows are sorted by rule");
    let mut missing = vec![];
    let mut rows = 0;
    for row in decisions.lines().take_while(|l| !l.starts_with("## The rows by the rule")).filter(|l| l.starts_with("| #")) {
        rows += 1;
        let n = number(&row[3..]);
        assert!(sorted.split('#').skip(1).any(|r| number(r) == n), "#{n} isn't sorted under a rule, or beside them");
        for by in amended.get(&n).into_iter().flatten() {
            if !row.split('#').skip(1).any(|r| number(r) == *by) {
                missing.push(format!("#{n} by #{by}"));
            }
        }
    }
    assert!(rows > 25, "{rows} rows");
    assert!(missing.is_empty(), "docs/decisions.md doesn't say that these were amended: {missing:?}");
}

/// The ledger stays short: what a result says is at most 130 words there, and the rest is in docs/results/. Every link to a full text
/// leads to one, and every full text has a row that links to it.
#[test]
fn the_ledger_is_short_and_its_full_texts_exist() {
    let ledger = read("docs/premises.md");
    let mut linked = BTreeSet::new();
    for row in ledger.lines().filter(|l| l.starts_with("| ") && l[2..].starts_with(|c: char| c.is_ascii_digit())) {
        let cols: Vec<&str> = row.split(" | ").collect();
        let n = cols[0].trim_start_matches("| ");
        let words = cols[1].split_whitespace().count();
        assert!(words <= 130, "#{n} takes {words} words in the ledger: move its reasoning to docs/results/");
        if let Some(i) = cols[1].find("](results/") {
            let to = cols[1][i + 2..].split(')').next().unwrap();
            assert!(to.ends_with(&format!("#{n}")), "#{n} links to {to}");
            linked.insert(to.replace('#', " "));
        }
    }
    let mut there = BTreeSet::new();
    for e in std::fs::read_dir(format!("{}/../docs/results", env!("CARGO_MANIFEST_DIR"))).unwrap() {
        let p = e.unwrap().path();
        let name = p.file_name().unwrap().to_string_lossy().to_string();
        for l in std::fs::read_to_string(&p).unwrap().lines() {
            if let Some(n) = l.strip_prefix("<a id=\"").and_then(|l| l.strip_suffix("\"></a>")) {
                there.insert(format!("results/{name} {n}"));
            }
        }
    }
    assert_eq!(linked, there, "the ledger's links and the full texts differ");
}

/// docs/tests.md lists the tables of verdicts and every pair of them. No pair may be missing, a check that is said to compare two has to use both, and a new table has to be listed (#415).
#[test]
fn every_two_tables_are_compared_or_excused() {
    let page = read("docs/tests.md");
    let code = read("rust/justify/src/second/tables.rs");
    let rows = read("rust/justify/src/second/mod.rs");
    // the functions of the program that stand by themselves, with their text
    let mut fns: Vec<(&str, String)> = vec![];
    for l in code.lines() {
        let head = l.strip_prefix("pub(super) ").unwrap_or(l);
        if let Some(rest) = head.strip_prefix("fn ") {
            fns.push((rest.split(['(', '<']).next().unwrap(), String::new()));
        }
        if let (Some(f), false) = (fns.last_mut(), l.trim_start().starts_with("//")) {
            f.1.push_str(l);
            f.1.push('\n');
        }
    }
    let text = |name: &str| fns.iter().find(|f| f.0 == name).map(|f| f.1.as_str()).unwrap_or_else(|| panic!("no function {name}"));
    let part = page.split("## Which tables have been compared").nth(1).expect("the section").split("\n## ").next().unwrap();
    let cells = |l: &str| -> Vec<String> { l.trim_matches('|').split(" | ").map(|c| c.trim().to_string()).collect() };
    let tables: Vec<Vec<String>> = part.lines().filter(|l| l.starts_with("| ")).map(cells).filter(|c| c.len() == 3 && c[1].starts_with('`')).collect();
    let pairs: Vec<Vec<String>> = part.lines().filter(|l| l.starts_with("| ")).map(cells).filter(|c| c.len() == 4 && c[0] != "One").collect();
    let verdict = |t: &str| tables.iter().find(|r| r[0] == t).map(|r| r[1].trim_matches('`').to_string()).unwrap_or_else(|| panic!("no table {t}"));
    assert!(tables.len() >= 9 && pairs.len() == tables.len() * (tables.len() - 1) / 2, "{} tables, {} pairs", tables.len(), pairs.len());
    let find = |a: &str, b: &str| -> Vec<&Vec<String>> { pairs.iter().filter(|p| (p[0] == a && p[1] == b) || (p[0] == b && p[1] == a)).collect() };
    for (i, a) in tables.iter().enumerate() {
        text(&verdict(&a[0]));
        for b in &tables[i + 1..] {
            assert_eq!(find(&a[0], &b[0]).len(), 1, "the pair {} and {}", a[0], b[0]);
        }
    }
    for p in &pairs {
        match p[2].as_str() {
            "compared" => {
                let check = p[3].split('`').nth(1).expect("the name of a check");
                let number = p[3].split(['(', ')']).nth(1).expect("the result");
                assert!(rows.contains(&format!("\"{number}\", {check})")), "{check} isn't the check of {number}");
                for t in [&p[0], &p[1]] {
                    assert!(text(check).contains(&format!("{}(", verdict(t))), "{check} doesn't ask the table on {t}");
                }
            }
            "through" => {
                for t in [&p[0], &p[1]] {
                    let leg = find(t, &p[3]);
                    assert!(leg.len() == 1 && leg[0][2] == "compared", "{t} wasn't compared with {}", p[3]);
                }
            }
            "apart" | "open" => assert!(p[3].len() > 20, "no reason for {} and {}", p[0], p[1]),
            other => panic!("{other}?"),
        }
    }
    // every function that gives a verdict is a table on the page, or is named there as none
    for (name, body) in &fns {
        let yes_or_no = body.split('{').next().unwrap().contains("-> bool");
        assert!(!yes_or_no || part.contains(&format!("`{name}`")), "{name} gives a verdict and isn't listed in docs/tests.md");
    }
}

/// docs/terms.md: every value of a shared word is on the page and in the program, every fact speaks of each of the nine tables once, an input that is named is one the table has, and every
/// input of every table is named somewhere. So a new input, a new value or a new table has to be put to all.
#[test]
fn every_fact_is_asked_or_excused() {
    let (page, code, words) = (read("docs/terms.md"), read("rust/justify/src/second/tables.rs"), read("rust/justify/src/second/terms.rs"));
    let cells = |l: &str| -> Vec<String> { l.trim_matches('|').split(" | ").map(|c| c.trim().to_string()).collect() };
    let ticked = |s: &str| -> Vec<String> { s.split('`').skip(1).step_by(2).map(str::to_string).collect() };
    // the words
    let in_program: Vec<(String, Vec<String>)> = words
        .lines()
        .filter_map(|l| l.strip_prefix("pub(super) enum "))
        .map(|l| (l.split(' ').next().unwrap().to_string(), l.split(['{', '}']).nth(1).unwrap().split(',').map(|v| v.trim().to_string()).collect()))
        .collect();
    let on_page: Vec<(String, Vec<String>)> = page.split("## The words").nth(1).unwrap().split("\n## ").next().unwrap().lines().filter(|l| l.starts_with("| `")).map(cells).map(|c| (ticked(&c[0])[0].clone(), ticked(&c[1]))).collect();
    assert!(in_program.len() >= 6);
    assert_eq!(in_program.iter().collect::<std::collections::BTreeSet<_>>(), on_page.iter().collect::<std::collections::BTreeSet<_>>(), "words in terms.rs and in docs/terms.md");
    // the inputs of each table: of the function, or of the one struct that it takes
    let tests = read("docs/tests.md");
    let tables: Vec<(String, Vec<String>)> = tests
        .lines()
        .filter(|l| l.starts_with("| "))
        .map(cells)
        .filter(|c| c.len() == 3 && c[1].starts_with('`') && c[2].starts_with('#'))
        .map(|c| {
            let name = c[1].trim_matches('`').to_string();
            let head = code.lines().find(|l| l.trim_start_matches("pub(super) ").starts_with(&format!("fn {name}("))).unwrap();
            let args = head.split(['(', ')']).find(|p| p.contains(": ")).unwrap();
            let inputs = if let Some(s) = args.split(": &").nth(1) {
                let body = code.split(&format!("struct {s} {{")).nth(1).unwrap().split("\n}").next().unwrap();
                body.lines().filter_map(|l| l.trim().strip_prefix("pub(super) ")).map(|l| l.split(':').next().unwrap().to_string()).collect()
            } else {
                args.split(", ").map(|a| a.split(':').next().unwrap().to_string()).collect()
            };
            (c[0].clone(), inputs)
        })
        .collect();
    assert!(tables.len() >= 9);
    let mut named: std::collections::BTreeSet<(String, String)> = Default::default();
    let facts: Vec<Vec<String>> = page.split("## Which table asks what").nth(1).unwrap().lines().filter(|l| l.starts_with("| ")).map(cells).filter(|c| c[0] != "Fact").collect();
    assert!(facts.len() >= 11);
    for f in &facts {
        assert_eq!(f.len(), 4, "{f:?}");
        let mut spoken: Vec<&str> = vec![];
        for (k, cell) in f[1..].iter().enumerate().filter(|(_, c)| c.as_str() != "none") {
            for part in cell.split("; ") {
                let (t, inputs) = tables.iter().filter(|t| part.starts_with(&t.0)).max_by_key(|t| t.0.len()).unwrap_or_else(|| panic!("{}: which table is {part:?}?", f[0]));
                spoken.push(t);
                if k == 0 {
                    assert!(!ticked(part).is_empty(), "{}: {part}", f[0]);
                    for i in ticked(part) {
                        assert!(inputs.contains(&i), "{}: the table on {t} has no input {i}", f[0]);
                        named.insert((t.clone(), i));
                    }
                } else {
                    assert!(part.len() > t.len() + 8, "{}: no reason for {t}", f[0]);
                }
            }
        }
        spoken.sort();
        let mut all: Vec<&str> = tables.iter().map(|t| t.0.as_str()).collect();
        all.sort();
        assert_eq!(spoken, all, "{}", f[0]);
    }
    for (t, inputs) in &tables {
        for i in inputs {
            assert!(named.contains(&(t.clone(), i.clone())), "docs/terms.md doesn't say what the input {i} of the table on {t} is about");
        }
    }
}

/// What an earlier result said, and a later one turned round. A page that is read as it stands may name the earlier one, or its theorem, only where it names the later one as well, in the same paragraph; and so may a line of docs/assurance.md on it.
/// To add one: the later result, the earlier ones, and the theorems that only say what follows if the earlier rule is supposed.
const TURNED_ROUND: [(u32, &[u32], &[&str]); 1] = [(563, &[466, 469, 472, 474], &["bars_iff", "may_not_enter", "surely_unused_is_open", "seat_for_each"])];

#[test]
fn a_rule_that_was_turned_round_is_not_told_as_it_was() {
    let pages = ["README.md", "docs/paper.md", "docs/paper-short.md", "docs/criticisms.md", "docs/core.md", "docs/rules.md", "docs/a-priori.md", "docs/tour.md", "docs/without-agreement.md", "docs/review-guide.md", "docs/open.md", "docs/principles.md", "docs/routes.md", "docs/assurance.md", "docs/glossary.md"];
    let mut told = vec![];
    for page in pages {
        let text = read(page);
        for par in text.split('\n') {
            for (later, earlier, theorems) in TURNED_ROUND {
                let names = |n: &u32| par.match_indices(&format!("#{n}")).any(|(i, m)| !par[i + m.len()..].starts_with(|c: char| c.is_ascii_digit()));
                let old = earlier.iter().any(names) || theorems.iter().any(|t| par.contains(&format!("`{t}`")));
                if old && !names(&later) {
                    told.push(format!("{page}: {}", par.chars().take(160).collect::<String>()));
                }
            }
        }
    }
    assert!(told.is_empty(), "these name what #563 turned round, and not #563 (see `TURNED_ROUND`):\n{}", told.join("\n"));
}

/// The model is in the program (the author, 2 January 2027): what is checked of it is checked against the records and the functions. No file of the two reads a page, but for the full texts of the results, which give reasons and decide nothing. The other way round is fine: a page is printed from the records, or compared with them here.
#[test]
fn the_model_is_checked_without_the_pages() {
    fn walk(dir: &std::path::Path, bad: &mut Vec<String>, seen: &mut u32) {
        for e in std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()) {
            if e.is_dir() {
                walk(&e, bad, seen);
            } else if e.extension().is_some_and(|x| x == "rs") {
                *seen += 1;
                let text = std::fs::read_to_string(&e).unwrap();
                bad.extend(text.lines().filter(|l| l.contains("include_str!(") && l.contains("docs/") && !l.contains("docs/results/")).map(|l| format!("{}: {}", e.display(), l.trim())));
            }
        }
    }
    let (mut bad, mut seen) = (vec![], 0);
    for part in ["justify/src", "records/src"] {
        walk(&std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(part), &mut bad, &mut seen);
    }
    assert!(seen > 50, "{seen} files");
    assert!(bad.is_empty(), "{bad:#?}");
}
