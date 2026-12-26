//! docs/premise-graph.md against the ledger, and its picture and roots table against its own tables.
//! docs/roots.md is the small one: a few conclusions, each joined straight to its roots.
//! The explainer page draws on the same.
//! UPDATE_GRAPH=1 rewrites the roots tables, the explainer's premises, the two .dot files in docs/img and (with Graphviz) the SVGs.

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

/// The conclusions of the small graph, in the order they are read, with a colour for the lines into each.
const CONCLUSIONS: [(&str, &str, &str); 7] = [
    ("#193", "Each body is its robot's", "#2b62b5"),
    ("#194", "First use gives a thing its owner", "#b4530a"),
    ("#263", "What one has said is its own stays so", "#23803c"),
    ("#195", "Title lasts through pauses", "#7a3fa0"),
    ("#197", "No tribute, no forced service", "#c0262d"),
    ("#198", "An attacker may be held, and no longer than the doubt lasts", "#0f7f86"),
    ("#124", "Whoever did the wrong owes the loss", "#555555"),
];

/// A root somebody could refuse: a normative premise or a reading. The rest are facts, logic and definitions.
fn refusable(kind: &str) -> bool {
    kind == "normative" || kind == "reading"
}

/// Of a conclusion, the roots one could refuse and the others, each in the order of the table of premises.
fn split_roots(id: &str, nodes: &Nodes, deps: &[Dep]) -> (Vec<String>, Vec<String>) {
    let all = roots(id, deps, &[]);
    assert_eq!(all.len(), 1, "{id} has alternatives: the small graph can't draw them");
    let of = |want: bool| nodes.iter().filter(|n| all[0].contains(&n.0) && refusable(&n.1) == want).map(|n| n.0.clone()).collect();
    (of(true), of(false))
}

fn small_table(nodes: &Nodes, deps: &[Dep]) -> String {
    let short: BTreeMap<&str, &str> = nodes.iter().map(|n| (n.0.as_str(), n.2.as_str())).collect();
    let mut o = String::from("| Conclusion | Rests on | and on these facts and definitions |\n|---|---|---|\n");
    let mut used: BTreeMap<String, u32> = BTreeMap::new();
    for (id, says, _) in CONCLUSIONS {
        let (a, b) = split_roots(id, nodes, deps);
        a.iter().for_each(|r| *used.entry(r.clone()).or_default() += 1);
        o += &format!("| {says} ({id}) | {} | {} |\n", a.join(", "), if b.is_empty() { "none".to_string() } else { b.join(", ") });
    }
    o += "\n| Premise | What it says | Conclusions it carries here |\n|---|---|---|\n";
    let mut rows: Vec<(u32, &String)> = nodes.iter().filter_map(|n| used.get(&n.0).map(|k| (*k, &n.0))).collect();
    rows.sort_by_key(|r| std::cmp::Reverse(r.0)); // stable: the order of the premises otherwise
    for (k, id) in rows {
        o += &format!("| {id} | {} | {k} |\n", short[id.as_str()]);
    }
    o
}

fn wrap(s: &str, width: usize) -> String {
    let (mut out, mut line) = (String::new(), 0);
    for w in s.split(' ') {
        if line > 0 && line + w.len() > width {
            out += "<br/>";
            line = 0;
        } else if line > 0 {
            out += " ";
        }
        out += w;
        line += w.len() + 1;
    }
    out
}

fn small_dot(nodes: &Nodes, deps: &[Dep]) -> String {
    let mut o = String::from("// Generated from docs/premise-graph.md by rust/tests/premise_graph.rs\ndigraph roots {\n  rankdir=LR; bgcolor=\"white\"; nodesep=0.16; ranksep=3.2;\n  node [fontname=\"Helvetica\", fontsize=13, shape=box, style=filled, margin=\"0.12,0.07\"];\n  edge [arrowsize=0.7, penwidth=1.6];\n");
    let all: Vec<(&str, &str, &str, Vec<String>)> = CONCLUSIONS.iter().map(|(id, says, c)| (*id, *says, *c, split_roots(id, nodes, deps).0)).collect();
    for (id, kind, short) in nodes.iter().filter(|n| all.iter().any(|c| c.3.contains(&n.0))) {
        let fill = if kind == "normative" { "#f6c9b8" } else { "#fbe6a2" };
        o += &format!("  \"{id}\" [fillcolor=\"{fill}\", penwidth=2, label=<<b>{id}</b><br/>{}>];\n", wrap(short, 34));
    }
    for (id, says, colour, from) in &all {
        o += &format!("  \"{id}\" [fillcolor=\"#ffffff\", color=\"{colour}\", penwidth=2.4, label=<<b>{}</b><br/><font point-size=\"10\">{id}</font>>];\n", wrap(says, 30));
        for f in from {
            o += &format!("  \"{f}\" -> \"{id}\" [color=\"{colour}\"];\n");
        }
    }
    o + "}\n"
}

/// The same for the explainer page, as one line of script: the premises with what they say, and each conclusion with the ones it rests on.
fn small_script(nodes: &Nodes, deps: &[Dep]) -> String {
    let all: Vec<(&str, Vec<String>)> = CONCLUSIONS.iter().map(|(id, says, _)| (*says, split_roots(id, nodes, deps).0)).collect();
    let premises: Vec<String> = nodes.iter().filter(|n| all.iter().any(|c| c.1.contains(&n.0))).map(|n| format!("[{:?},{:?}]", n.0, n.2)).collect();
    let ends: Vec<String> = all.iter().map(|(says, from)| format!("[{says:?},{from:?}]")).collect();
    format!("const PREMISES=[{}],ENDS=[{}];", premises.join(","), ends.join(","))
}

#[test]
fn the_small_graph_matches_the_tables() {
    let (nodes, deps) = load(&read("docs/premise-graph.md"));
    let doc = read("docs/roots.md");
    let (b, e) = ("<!-- roots:begin (generated) -->\n", "<!-- roots:end -->");
    let (i, j) = (doc.find(b).unwrap() + b.len(), doc.find(e).unwrap());
    let (want, graph) = (small_table(&nodes, &deps), small_dot(&nodes, &deps));
    let (page, script) = (read("docs/explainer/index.html"), small_script(&nodes, &deps));
    let (pb, pe) = ("/* roots:begin (generated) */", "/* roots:end */");
    let (k, l) = (page.find(pb).unwrap() + pb.len(), page.find(pe).unwrap());
    if std::env::var_os("UPDATE_GRAPH").is_some() {
        std::fs::write(path("docs/explainer/index.html"), format!("{}{script}{}", &page[..k], &page[l..])).unwrap();
        std::fs::write(path("docs/roots.md"), format!("{}{want}{}", &doc[..i], &doc[j..])).unwrap();
        std::fs::write(path("docs/img/roots.dot"), &graph).unwrap();
        let ok = std::process::Command::new("dot").args(["-Tsvg", "-o", &path("docs/img/roots.svg"), &path("docs/img/roots.dot")]).status();
        assert!(ok.expect("Graphviz's dot is needed").success());
        return;
    }
    assert_eq!(&doc[i..j], want, "docs/roots.md is stale: run with UPDATE_GRAPH=1");
    assert_eq!(read("docs/img/roots.dot"), graph, "the small picture is stale: run with UPDATE_GRAPH=1");
    assert_eq!(&page[k..l], script, "the explainer's premises are stale: run with UPDATE_GRAPH=1");
    let svg = read("docs/img/roots.svg");
    for (id, _, _) in CONCLUSIONS {
        assert!(svg.contains(id), "the small SVG lacks {id}: run with UPDATE_GRAPH=1");
    }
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
