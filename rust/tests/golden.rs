//! Golden files (tests/golden/): reports that pin the engine, and the studies built on it.
//! `engine_*.txt` start with the command that makes them (`# report ARGS`); `variation_NAME.txt` is the
//! output of `ae variation NAME`; `justify_*.txt` start with `# justify ARGS`. Lines with equal counts may come in any order.
//!   cargo test --release                     # quick files
//!   AE_GOLDEN_ALL=1 cargo test --release     # every file
//!   AE_GOLDEN_ONLY=substr                    # only files whose name contains substr
//! New files: `ae write-golden tests/golden` writes those not yet there.

use std::fs;
use std::path::Path;

/// Lines in order, except that runs of count lines with the same count are sorted.
fn normalise(text: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut run: Vec<String> = Vec::new();
    let mut run_key = String::new();
    for line in text.lines() {
        let key = line.split_whitespace().next().unwrap_or("").to_string();
        let is_count = line.starts_with("  ") && key.starts_with(|c: char| c.is_ascii_digit());
        if !is_count || key != run_key {
            run.sort();
            out.append(&mut run);
        }
        run_key = if is_count { key } else { String::new() };
        if is_count {
            run.push(line.to_string());
        } else {
            out.push(line.to_string());
        }
    }
    run.sort();
    out.append(&mut run);
    out
}

fn check(name: &str, want: &str, got: &str) -> bool {
    let (w, g) = (normalise(want), normalise(got));
    if w == g {
        return true;
    }
    eprintln!("MISMATCH {name}");
    if let Some((i, (a, b))) = w.iter().zip(g.iter()).enumerate().find(|(_, (a, b))| a != b) {
        eprintln!("  line {i}:\n    want {a}\n    got  {b}");
    }
    if w.len() != g.len() {
        eprintln!("  lines: want {} got {}", w.len(), g.len());
    }
    false
}

/// Files checked by default: the justification model's (small exhaustive checks, fast), and the engine at one
/// round as a smoke test. The survival studies (variation_*) and longer engine runs are corroboration, not
/// the criterion (src/justice.rs), and run only with AE_GOLDEN_ALL.
fn quick(name: &str, args: &str) -> bool {
    let h: usize = args.split_whitespace().last().and_then(|s| s.parse().ok()).unwrap_or(9);
    name.starts_with("engine_") && h == 1
}

#[test]
fn golden() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/golden");
    let all = std::env::var("AE_GOLDEN_ALL").is_ok();
    let only = std::env::var("AE_GOLDEN_ONLY").ok();
    let mut names: Vec<String> = fs::read_dir(&dir).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
    names.sort();
    let (mut ok, mut bad, mut skipped) = (0, 0, 0);
    for name in names {
        let want = fs::read_to_string(dir.join(&name)).unwrap();
        let first = want.lines().next().unwrap_or("");
        let args = first.strip_prefix("# report ").or(first.strip_prefix("# justify ")).unwrap_or("").to_string();
        let selected = match &only {
            Some(s) => name.contains(s.as_str()),
            None => all || name.starts_with("justify_") && name != "justify_gifts4.txt" && name != "justify_compensation3.txt" || quick(&name, &args),
        };
        if !selected {
            skipped += 1;
            continue;
        }
        let got = if let Some(v) = name.strip_prefix("variation_").and_then(|n| n.strip_suffix(".txt")) {
            ae::experiments::by_name(v).expect("unknown variation")
        } else if name.starts_with("justify_") {
            ae::justify::golden(&args)
        } else {
            ae::report::golden(&args)
        };
        if check(&name, &want, &got) {
            ok += 1;
        } else {
            bad += 1;
        }
    }
    eprintln!("golden: {ok} identical, {bad} different, {skipped} skipped");
    assert_eq!(bad, 0);
}
