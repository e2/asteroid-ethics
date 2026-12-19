//! docs/premise-graph.md against the ledger, and its picture and roots table against its own tables.
//! UPDATE_GRAPH=1 rewrites the roots table, docs/img/premise-graph.dot and (with Graphviz) the SVG.

use std::collections::{BTreeMap, BTreeSet};

fn path(p: &str) -> String {
    format!("{}/../{p}", env!("CARGO_MANIFEST_DIR"))
}

fn read(p: &str) -> String {
    std::fs::read_to_string(path(p)).unwrap_or_default()
}

struct Dep {
    to: String,
    kind: String,
    from: Vec<String>,
}

type Nodes = Vec<(String, String, String)>;
type Set = BTreeSet<String>;

/// The rows of the first table after a heading.
fn table(doc: &str, heading: &str) -> Vec<Vec<String>> {
    let at = doc.find(&format!("\n## {heading}\n")).unwrap_or_else(|| panic!("no section {heading}"));
    let rows = doc[at + 1..].lines().skip(1).skip_while(|l| !l.starts_with('|')).take_while(|l| l.starts_with('|')).skip(2);
    rows.map(|l| l.trim_matches('|').split(" | ").map(|c| c.trim().to_string()).collect()).collect()
}

fn load(doc: &str) -> (Nodes, Vec<Dep>) {
    let nodes: Nodes = table(doc, "The premises").into_iter().map(|r| (r[0].clone(), r[1].clone(), r[2].clone())).collect();
    let deps: Vec<Dep> = table(doc, "The dependencies")
        .into_iter()
        .map(|r| Dep { to: r[0].clone(), kind: r[1].clone(), from: r[2].split(" + ").map(str::to_string).collect() })
        .collect();
    let names: Set = nodes.iter().map(|n| n.0.clone()).collect();
    assert_eq!(names.len(), nodes.len(), "a premise is listed twice");
    for d in &deps {
        for n in d.from.iter().chain([&d.to]) {
            assert!(names.contains(n), "the dependencies name {n}, which isn't a listed premise");
        }
        assert!(["gives", "used by", "gives in part", "supports", "rival", "leaves open"].contains(&d.kind.as_str()), "unknown type {}", d.kind);
    }
    (nodes, deps)
}

/// A full derivation, as against support, a rival or a partial one.
fn full(d: &Dep) -> bool {
    d.kind == "gives" || d.kind == "used by"
}

/// The sets of roots a node rests on, one for each choice among alternatives. Panics on a cycle.
fn roots(n: &str, deps: &[Dep], above: &[&str]) -> Vec<Set> {
    assert!(!above.contains(&n), "{n} rests on itself: {above:?}");
    let above: Vec<&str> = above.iter().copied().chain([n]).collect();
    let mut out: Vec<Set> = vec![];
    for d in deps.iter().filter(|d| full(d) && d.to == n) {
        let mut sets = vec![Set::new()];
        for f in &d.from {
            let fs = roots(f, deps, &above);
            sets = sets.iter().flat_map(|s| fs.iter().map(move |t| s | t)).collect();
        }
        out.extend(sets);
    }
    if out.is_empty() {
        out.push([n.to_string()].into());
    }
    out
}

/// Everything a node rests on by full derivations, itself included, over all alternatives.
fn rests_on(n: &str, deps: &[Dep]) -> Set {
    let mut seen: Set = [n.to_string()].into();
    loop {
        let more: Set = deps.iter().filter(|d| full(d) && seen.contains(&d.to)).flat_map(|d| d.from.clone()).collect();
        if more.is_subset(&seen) {
            return seen;
        }
        seen.extend(more);
    }
}

fn is_root(n: &str, deps: &[Dep]) -> bool {
    !deps.iter().any(|d| full(d) && d.to == n)
}

fn roots_table(nodes: &Nodes, deps: &[Dep]) -> String {
    let order: BTreeMap<&str, usize> = nodes.iter().enumerate().map(|(i, n)| (n.0.as_str(), i)).collect();
    let list = |s: &Set| {
        let mut v: Vec<&String> = s.iter().collect();
        v.sort_by_key(|n| order[n.as_str()]);
        v.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(", ")
    };
    let core = roots("title", deps, &[]);
    assert_eq!(core.len(), 1, "title has alternatives: say which one is the core");
    let mut out = format!("*Core*, the roots of title to goods: {}.\n\n| Result | Roots |\n|---|---|\n", list(&core[0]));
    for (id, kind, short) in nodes.iter().filter(|n| n.1 == "result") {
        let _ = kind;
        let alts: Vec<String> = roots(id, deps, &[])
            .iter()
            .map(|s| if core[0].is_subset(s) { format!("*core*, {}", list(&(s - &core[0]))) } else { list(s) })
            .collect();
        out += &format!("| {short} ({id}) | {} |\n", alts.join("; **or** "));
    }
    out
}

fn dot(nodes: &Nodes, deps: &[Dep]) -> String {
    let mut o = String::from("// Generated from docs/premise-graph.md by rust/tests/premise_graph.rs\ndigraph premises {\n  rankdir=TB; bgcolor=\"white\"; nodesep=0.22; ranksep=0.5; newrank=true;\n  node [fontname=\"Helvetica\", fontsize=13, shape=box, style=filled, margin=\"0.11,0.07\"];\n  edge [arrowsize=0.7];\n");
    for (id, kind, short) in nodes {
        let (fill, root) = (
            match kind.as_str() {
                "normative" => "#f6c9b8",
                "reading" => "#fbe6a2",
                "definition" => "#dccbf0",
                "fact" => "#bfe0c8",
                "logic" => "#c9dcf2",
                "result" => "#dddddd",
                "convention" | "verdict" => "#ffffff",
                k => panic!("unknown kind {k}"),
            },
            is_root(id, deps),
        );
        let style = match kind.as_str() {
            "result" => "fillcolor=\"#dddddd\", color=\"#555555\"".to_string(),
            "convention" => "fillcolor=\"#ffffff\", color=\"#777777\", style=\"rounded,dashed\"".to_string(),
            _ if root => format!("fillcolor=\"{fill}\", penwidth=2.4"),
            _ => "fillcolor=\"#ffffff\"".to_string(),
        };
        // break the description at the space nearest its middle
        let mid = short.len() / 2;
        let cut = short.match_indices(' ').map(|(i, _)| i).min_by_key(|i| i.abs_diff(mid)).filter(|_| short.len() > 22);
        let text = cut.map_or(short.clone(), |i| format!("{}<br/>{}", &short[..i], &short[i + 1..]));
        let tag = if root && !matches!(kind.as_str(), "result" | "convention") { format!("<br/><font point-size=\"10\">{kind}</font>") } else { String::new() };
        o += &format!("  \"{id}\" [{style}, label=<<b>{id}</b><br/>{text}{tag}>];\n");
    }
    for (i, d) in deps.iter().enumerate() {
        let style = match d.kind.as_str() {
            "gives" => "color=\"#111111\", penwidth=1.6",
            "used by" => "color=\"#2b62b5\", penwidth=1.3",
            "gives in part" => "color=\"#c8680a\", style=dashed, penwidth=1.5",
            "supports" => "color=\"#23803c\", style=dashed, penwidth=1.5",
            "rival" => "color=\"#c0262d\", style=dotted, penwidth=1.8, dir=both",
            _ => "color=\"#777777\", style=dotted, penwidth=1.4",
        };
        if d.from.len() == 1 {
            o += &format!("  \"{}\" -> \"{}\" [{style}];\n", d.from[0], d.to);
        } else {
            let colour = style.split('"').nth(1).unwrap();
            o += &format!("  j{i} [shape=circle, label=\"\", width=0.1, height=0.1, fixedsize=true, fillcolor=\"{colour}\", color=\"{colour}\"];\n");
            for f in &d.from {
                o += &format!("  \"{f}\" -> j{i} [{style}, arrowhead=none];\n");
            }
            o += &format!("  j{i} -> \"{}\" [{style}];\n", d.to);
        }
    }
    o + "}\n"
}

/// R, C and F ids in a text, `R1–R5` spelled out.
fn ids(s: &str) -> Set {
    let is = |t: &str| t.starts_with(['R', 'C', 'F']) && t.chars().nth(1).is_some_and(|c| c.is_ascii_digit());
    let words: Vec<&str> = s.split(|c: char| !(c.is_alphanumeric() || "–′″‴".contains(c))).collect();
    let mut out = Set::new();
    for w in words {
        match w.split_once('–') {
            Some((a, b)) if is(a) && is(b) => {
                let n = |t: &str| t[1..].parse::<u32>().unwrap();
                out.extend((n(a)..=n(b)).map(|i| format!("{}{i}", &a[..1])));
            }
            _ if is(w) => {
                out.insert(w.to_string());
            }
            _ => {}
        }
    }
    out
}

#[test]
fn the_graph_agrees_with_the_ledger() {
    let (nodes, deps) = load(&read("docs/premise-graph.md"));
    let ledger = read("docs/premises.md");
    let s1 = &ledger[..ledger.find("## 2. Results").unwrap()];
    let defined: Set = s1.lines().filter_map(|l| l.strip_prefix("| ")).flat_map(|l| ids(l.split(" | ").next().unwrap())).collect();
    let drawn: Set = nodes.iter().flat_map(|n| ids(&n.0)).collect();
    assert!(defined.len() > 35, "the ledger's premises weren't found");
    assert_eq!(drawn, defined, "the graph and premises.md §1 list different premises");
    for (id, _, _) in nodes.iter().filter(|n| n.1 == "result") {
        let row = ledger.lines().find(|l| l.starts_with(&format!("| {} |", &id[1..]))).unwrap_or_else(|| panic!("no result {id}"));
        let rests: Set = rests_on(id, &deps).iter().flat_map(|n| ids(n)).collect();
        // C ids are choices a result is stated for, not what it rests on
        let cell = row.split(" | ").nth(2).unwrap().split("; not ").next().unwrap(); // "; not R4: …" says what isn't used
        let missing: Vec<String> = ids(cell).into_iter().filter(|p| !p.starts_with('C') && !rests.contains(p)).collect();
        assert!(missing.is_empty(), "the ledger says {id} uses {missing:?}; the graph doesn't");
    }
}

#[test]
fn the_picture_and_the_roots_match_the_tables() {
    let doc = read("docs/premise-graph.md");
    let (nodes, deps) = load(&doc);
    for n in &nodes {
        roots(&n.0, &deps, &[]); // no cycles
    }
    let (b, e) = ("<!-- roots:begin (generated) -->\n", "<!-- roots:end -->");
    let (i, j) = (doc.find(b).unwrap() + b.len(), doc.find(e).unwrap());
    let (want, graph) = (roots_table(&nodes, &deps), dot(&nodes, &deps));
    if std::env::var_os("UPDATE_GRAPH").is_some() {
        std::fs::write(path("docs/premise-graph.md"), format!("{}{want}{}", &doc[..i], &doc[j..])).unwrap();
        std::fs::write(path("docs/img/premise-graph.dot"), &graph).unwrap();
        let ok = std::process::Command::new("dot").args(["-Tsvg", "-o", &path("docs/img/premise-graph.svg"), &path("docs/img/premise-graph.dot")]).status();
        assert!(ok.expect("Graphviz's dot is needed").success());
        return;
    }
    assert_eq!(&doc[i..j], want, "the roots table is stale: run with UPDATE_GRAPH=1");
    assert_eq!(read("docs/img/premise-graph.dot"), graph, "the picture is stale: run with UPDATE_GRAPH=1");
    let svg = read("docs/img/premise-graph.svg").replace("&#39;", "'");
    for n in &nodes {
        assert!(svg.contains(&n.0), "the SVG lacks {}: run with UPDATE_GRAPH=1", n.0);
    }
}
