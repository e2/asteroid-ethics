//! `ae colony`: running, logging, replaying and watching the world of colony.rs.
//!
//!   ae colony [--seed N] [--turns N, 150] [--crew N, 9] [--bad N, 2] [--wear PERCENT, 6]
//!             in a terminal: watch it, forward and back; else print the log
//!     --log FILE               write the log
//!     --replay FILE [--until T]   play a log again; from turn T, or where it ends, the characters go on by themselves
//!     --plain                  print the log
//!     --survey N               N worlds from --seed on: every case for review or with a hard verdict, with where to see it
//!
//! A log is the acts, one a line, under the turn they belong to. Lines that start with `|` say what came of them
//! and are worked out again on replay, so a log can be edited: change, add or remove acts and replay it. Its last
//! line has a digest of the end, so a replay says whether it came out the same.
//!
//! What to look for in a log: `review` (no ledger row was found for the case, or a sound robot did wrong), `hard`
//! (the ledger's verdict, and somebody loses by it), `BROKEN` (the simulator contradicts itself).

use crate::colony::{amount, Act, Ground, Id, Line, Step, Tag, What, World, H, NAMES, W};
use crate::colony_law::{crossing, Kind, Passage, ROLES};
use crate::colony_mind::{decide, weather, world, Setup};
use crate::sim::{fit, strip, Keys};
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::fmt::Write;
use std::hash::{Hash, Hasher};

const RED: &str = "\x1b[31m";
const DIM: &str = "\x1b[2m";
const BOLD: &str = "\x1b[1m";
const REV: &str = "\x1b[7m";
const OFF: &str = "\x1b[0m";
/// A colour for each unit, and for its places.
const HUES: [&str; 6] = ["\x1b[36m", "\x1b[33m", "\x1b[32m", "\x1b[35m", "\x1b[34m", "\x1b[96m"];
/// How long a wrong may stay open before the end of a run asks why, in turns.
const STALE: u32 = 30;

#[derive(Clone, Debug)]
enum Entry {
    Did(Step),
    Came(Line),
}

/// A run: the world before each turn and after the last, and what happened in each.
struct Run {
    set: Setup,
    worlds: Vec<World>,
    turns: Vec<Vec<Entry>>,
}

/// The acts of a log, turn by turn.
type Script = Vec<Vec<Step>>;

/// Case -> how many, the first turn that shows it, and its text.
type Cases = BTreeMap<String, (usize, usize, String)>;

/// Apply one step and record it with what came of it. An act of a character that can't be done is no act; one
/// from a log or typed is reported.
fn apply(w: &mut World, step: Step, given: bool, out: &mut Vec<Entry>) {
    let before = w.wrongs.len();
    let done = w.act(&step);
    if done.is_err() && !given {
        w.out.clear();
        return;
    }
    out.push(Entry::Did(step));
    if let Err(why) = done {
        w.out.clear();
        out.push(Entry::Came(Line { tag: Tag::Impossible, key: "impossible".into(), text: why, cite: "" }));
        return;
    }
    out.extend(w.out.drain(..).map(Entry::Came));
    sound(w, before, out);
}

/// Wrongs since number `from` that a robot of sound character did, other than by mistake.
fn sound(w: &World, from: usize, out: &mut Vec<Entry>) {
    for k in from..w.wrongs.len() {
        let x = &w.wrongs[k];
        let sound = x.by == Some(x.hand) && !w.units[x.hand].now().ill();
        if sound && !x.mistake {
            let text = format!("{}, of sound character, did wrong {k}: its character or the rule is off", NAMES[x.hand]);
            out.push(Entry::Came(Line { tag: Tag::Review, key: format!("a sound robot's {}", x.what.name()), text, cite: "" }));
        }
    }
}

impl Run {
    fn new(set: Setup) -> Run {
        Run { set, worlds: vec![world(&set)], turns: vec![] }
    }
    fn now(&self) -> &World {
        self.worlds.last().unwrap()
    }
    /// One turn: the acts of a script, or `first` (typed) and then whatever befalls and the characters choose.
    fn turn(&mut self, script: Option<&[Step]>, first: Option<Step>) {
        let mut w = self.now().clone();
        let mut out = vec![];
        if let Some(steps) = script {
            for s in steps {
                apply(&mut w, s.clone(), true, &mut out);
            }
        } else {
            let typed = first.as_ref().and_then(|s| s.who);
            if let Some(s) = first {
                apply(&mut w, s, true, &mut out);
            }
            for s in weather(&w, &self.set) {
                apply(&mut w, s, false, &mut out);
            }
            for u in (0..w.units.len()).filter(|&u| Some(u) != typed) {
                for s in decide(&w, u, &self.set) {
                    apply(&mut w, s, false, &mut out);
                }
            }
        }
        let before = w.wrongs.len();
        w.tick();
        out.extend(w.out.drain(..).map(Entry::Came));
        sound(&w, before, &mut out);
        self.worlds.push(w);
        self.turns.push(out);
    }
    /// Go on to the last turn of the setup, by the script as far as it goes.
    fn finish(&mut self, script: &Script) {
        while self.turns.len() < self.set.turns as usize {
            let t = self.turns.len();
            self.turn(script.get(t).map(|v| v.as_slice()), None);
        }
    }
    /// Back to the start of turn t, the rest forgotten.
    fn fork(&mut self, t: usize) {
        self.worlds.truncate(t + 1);
        self.turns.truncate(t);
    }
    fn lines(&self) -> impl Iterator<Item = (usize, &Line)> {
        self.turns.iter().enumerate().flat_map(|(t, v)| v.iter().filter_map(move |e| if let Entry::Came(l) = e { Some((t, l)) } else { None }))
    }
    fn flagged(&self, t: usize) -> bool {
        self.turns[t].iter().any(|e| matches!(e, Entry::Came(l) if matches!(l.tag, Tag::Review | Tag::Hard | Tag::Broken | Tag::Impossible)))
    }

    /// Wrongs still open long after, and why: (turn, key, text).
    fn stale(&self) -> Vec<(usize, String, String)> {
        let w = self.now();
        let mut out = vec![];
        for (k, x) in w.wrongs.iter().enumerate().filter(|(_, x)| x.closed.is_none() && x.turn + STALE <= w.turn) {
            let by = x.by.unwrap();
            let why = if !x.seen.iter().any(|&u| u != x.hand && w.units[u].kind == Kind::Robot) {
                "nobody is left that saw it"
            } else if w.units[x.to].kind != Kind::Robot && !x.lasts {
                "whoever it was done to can't claim it now"
            } else if x.what.life() && x.lasts && w.units[by].held.is_some() {
                "its doer is held, and nothing has shown that it is over"
            } else if x.what.life() && x.lasts {
                "its doer is at large"
            } else if x.owed != [0, 0] && (0..2).all(|s| x.owed[s] == 0 || w.units[by].goods[s] == 0) {
                "its doer has nothing to pay with"
            } else if x.what == What::Gag && x.lasts {
                "still silenced"
            } else if x.what == What::Gag {
                "never heard since"
            } else {
                "not collected"
            };
            let text = format!("wrong {k} ({} by {} to {}, turn {}, {} owed): {why}", x.what.name(), NAMES[by], NAMES[x.to], x.turn, amount(x.owed));
            out.push((x.turn as usize, format!("{}: {why}", x.what.name()), text));
        }
        out
    }

    /// The log: acts, what came of them, and the world's state now and then.
    fn log(&self) -> String {
        let s = &self.set;
        let mut out = String::from("# ae colony: acts, one a line. Lines with | say what came of them and are worked out again:\n# edit the acts, and play it with ae colony --replay FILE [--until TURN]\n");
        writeln!(out, "set seed {} crew {} bad {} wear {} turns {}", s.seed, s.crew, s.bad, s.wear, s.turns).unwrap();
        for (t, v) in self.turns.iter().enumerate() {
            writeln!(out, "turn {t}").unwrap();
            if t % 10 == 0 {
                out += &state(&self.worlds[t]);
            }
            for e in v {
                match e {
                    Entry::Did(s) => writeln!(out, "  {s}").unwrap(),
                    Entry::Came(l) => writeln!(out, "    | {}: {}{}", l.tag.name(), l.text, cite(l)).unwrap(),
                }
            }
        }
        writeln!(out, "| the end, after {} turns", self.turns.len()).unwrap();
        out += &state(self.now());
        for (k, (n, t, text)) in self.cases() {
            writeln!(out, "| {k}: {n}, first in turn {t}: {text}").unwrap();
        }
        writeln!(out, "| digest {:016x}", digest(self.now())).unwrap();
        out
    }

    /// The cases to look at.
    fn cases(&self) -> Cases {
        let mut m = Cases::new();
        for (t, l) in self.lines().filter(|(_, l)| matches!(l.tag, Tag::Review | Tag::Hard | Tag::Broken)) {
            m.entry(format!("{}: {}", l.tag.name(), l.key)).or_insert((0, t, l.text.clone())).0 += 1;
        }
        for (t, k, text) in self.stale() {
            m.entry(format!("still open: {k}")).or_insert((0, t, text)).0 += 1;
        }
        m
    }
}

fn cite(l: &Line) -> String {
    if l.cite.is_empty() {
        String::new()
    } else {
        format!(" ({})", l.cite)
    }
}

/// The state in full, a line a unit, and what is open between them.
fn state(w: &World) -> String {
    let mut out = String::new();
    for (u, x) in w.units.iter().enumerate() {
        let places = w.tiles.iter().filter(|t| t.owner == Some(u)).count();
        writeln!(out, "    | {} at {},{}: {} {}, mind {}, charge {}, has {}, {places} places{}", x.name, x.at.0, x.at.1, x.now().name(), x.kind.name(), x.mind, x.charge, amount(x.goods), strip(&marks(w, u))).unwrap();
    }
    for (k, x) in w.wrongs.iter().enumerate().filter(|(_, x)| x.closed.is_none()) {
        let on = if x.lasts { ", going on" } else { "" };
        writeln!(out, "    | wrong {k} is open: {} by {} to {}, {} owed{on}", x.what.name(), x.by.map_or("nobody", |b| NAMES[b]), NAMES[x.to], amount(x.owed)).unwrap();
    }
    out
}

fn digest(w: &World) -> u64 {
    let mut h = rustc_hash::FxHasher::default();
    format!("{w:?}").hash(&mut h);
    h.finish()
}

/// A log read back: its setup, its acts, and the digest it ends with.
fn read_log(text: &str) -> Result<(Setup, Script, Option<u64>), String> {
    let (mut set, mut script, mut end): (Setup, Script, Option<u64>) = (Setup::default(), vec![], None);
    for (i, line) in text.lines().enumerate() {
        let t: Vec<&str> = line.split_whitespace().collect();
        let at = |e: String| format!("line {}: {e}", i + 1);
        match t.as_slice() {
            ["|", "digest", d] => end = u64::from_str_radix(d, 16).ok(),
            [] => {}
            [x, ..] if x.starts_with('|') || x.starts_with('#') => {}
            ["set", rest @ ..] => {
                for kv in rest.chunks(2) {
                    let v: u64 = kv.get(1).and_then(|v| v.parse().ok()).ok_or_else(|| at("can't read the setup".into()))?;
                    match kv[0] {
                        "seed" => set.seed = v,
                        "crew" => set.crew = v as usize,
                        "bad" => set.bad = v as usize,
                        "wear" => set.wear = v as usize,
                        "turns" => set.turns = v as u32,
                        x => return Err(at(format!("no setting \"{x}\""))),
                    }
                }
            }
            ["turn", n] => {
                let n: usize = n.parse().map_err(|_| at("no turn number".into()))?;
                if n < script.len() || n > 5000 {
                    return Err(at(format!("turn {n} is out of order")));
                }
                script.resize(n + 1, vec![]);
            }
            _ => script.last_mut().ok_or_else(|| at("an act before the first turn".into()))?.push(Step::parse(line).map_err(at)?),
        }
    }
    check(&set)?;
    Ok((set, script, end))
}

fn check(s: &Setup) -> Result<(), String> {
    if s.crew == 0 || s.crew > NAMES.len() || s.bad > s.crew || s.wear > 100 || s.turns > 5000 {
        return Err("--crew 1 to 26, --bad no more than the crew, --wear 0 to 100, --turns up to 5000".into());
    }
    Ok(())
}

pub fn cli(args: &[String]) -> String {
    run_cli(args).unwrap_or_else(|e| {
        eprintln!("ae colony: {e}");
        std::process::exit(2)
    })
}

fn run_cli(args: &[String]) -> Result<String, String> {
    let known = ["--seed", "--turns", "--crew", "--bad", "--wear", "--log", "--replay", "--until", "--survey"];
    let mut opts: BTreeMap<&str, &str> = BTreeMap::new();
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        if a == "--plain" {
            opts.insert(a, "");
            i += 1;
        } else if known.contains(&a) {
            opts.insert(a, args.get(i + 1).ok_or(format!("{a} needs a value"))?);
            i += 2;
        } else {
            return Err(format!("unknown option {a}"));
        }
    }
    let num = |k: &str| opts.get(k).map(|v| v.parse::<u32>().map(u64::from).map_err(|_| format!("{k} needs a number, not {v}"))).transpose();
    let (mut set, mut script, mut end) = (Setup::default(), vec![], None);
    if let Some(f) = opts.get("--replay") {
        if ["--seed", "--crew", "--bad", "--wear", "--survey"].iter().any(|k| opts.contains_key(k)) {
            return Err("a replay starts from the log's own setup; edit its \"set\" line instead".into());
        }
        let text = std::fs::read_to_string(f).map_err(|e| format!("can't read {f}: {e}"))?;
        (set, script, end) = read_log(&text)?;
    } else if opts.contains_key("--until") {
        return Err("--until goes with --replay".into());
    } else if let Some(v) = num("--seed")? {
        set.seed = v;
    } else if !opts.contains_key("--survey") {
        set.seed = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos() as u64 % 100_000;
    }
    if let Some(v) = num("--turns")? {
        set.turns = v as u32;
        end = None;
    }
    set.crew = num("--crew")?.map_or(set.crew, |v| v as usize);
    set.bad = num("--bad")?.map_or(set.bad, |v| v as usize);
    set.wear = num("--wear")?.map_or(set.wear, |v| v as usize);
    check(&set)?;
    if let Some(n) = num("--survey")? {
        return Ok(survey(set, n.max(1)));
    }
    if let Some(t) = num("--until")? {
        script.truncate(t as usize);
        end = None;
    }
    let mut run = Run::new(set);
    run.finish(&script);
    if let Some(d) = end {
        let same = digest(run.now()) == d;
        eprintln!("{}", if same { "the replay ends as the log does" } else { "the replay ends otherwise than the log: it was edited, or the rules have changed since" });
    }
    if let Some(f) = opts.get("--log") {
        std::fs::write(f, run.log()).map_err(|e| format!("can't write {f}: {e}"))?;
        eprintln!("wrote {f}");
    }
    if opts.contains_key("--plain") {
        return Ok(run.log());
    }
    match Keys::open() {
        Some(keys) => watch(run, keys),
        None if !opts.contains_key("--log") => return Ok(run.log()),
        None => {}
    }
    Ok(String::new())
}

/// Many worlds: each case to look at, how often it comes up, and the first seed and turn that show it; and what of
/// the rules no world has exercised.
fn survey(set: Setup, n: u64) -> String {
    let one = |seed: u64| {
        let mut run = Run::new(Setup { seed, ..set });
        run.finish(&vec![]);
        let mut done: BTreeMap<String, usize> = BTreeMap::new();
        for e in run.turns.iter().flatten() {
            let key = match e {
                Entry::Did(s) => format!("act {}", s.to_string().split(' ').nth(1).unwrap()),
                Entry::Came(l) => format!("{} {}", l.tag.name(), l.key),
            };
            *done.entry(key).or_default() += 1;
        }
        let w = run.now();
        let kinds = [Kind::Robot, Kind::Drone, Kind::Good].map(|k| w.units.iter().filter(|x| x.kind == k).count());
        let open = w.wrongs.iter().filter(|x| x.closed.is_none()).count();
        (seed, run.cases(), done, [kinds[0], kinds[1], kinds[2], w.wrongs.len(), open])
    };
    let all: Vec<_> = (set.seed..set.seed + n).into_par_iter().map(one).collect();
    // case -> times, worlds, the first seed, and its turn and text there
    let mut cases: BTreeMap<String, (usize, usize, u64, usize, String)> = BTreeMap::new();
    let mut done: BTreeMap<String, usize> = BTreeMap::new();
    let mut sums = [0; 5];
    for (seed, c, d, s) in all {
        for (k, (times, t, text)) in c {
            let e = cases.entry(k).or_insert((0, 0, seed, t, text));
            e.0 += times;
            e.1 += 1;
        }
        d.into_iter().for_each(|(k, v)| *done.entry(k).or_default() += v);
        (0..5).for_each(|i| sums[i] += s[i]);
    }
    let avg = |i: usize| sums[i] as f64 / n as f64;
    let mut out = format!("{n} worlds of {} turns, seeds {} to {}, crew {}, {} ill-willed, wear {}%\n", set.turns, set.seed, set.seed + n - 1, set.crew, set.bad, set.wear);
    writeln!(out, "at the end, on average: {:.1} robots, {:.1} drones, {:.1} goods; {:.1} wrongs done, {:.1} still open\n", avg(0), avg(1), avg(2), avg(3), avg(4)).unwrap();
    writeln!(out, "{:>7} {:>6}  case, and the first world that shows it", "times", "worlds").unwrap();
    for (k, (c, worlds, seed, t, text)) in &cases {
        writeln!(out, "{c:>7} {worlds:>6}  {k}\n                 seed {seed}, turn {t}: {text}").unwrap();
    }
    // passages the table has an answer for that no world showed
    let kinds = [Kind::Robot, Kind::Drone, Kind::Good];
    let mut unseen = vec![];
    for (from, to) in kinds.iter().flat_map(|&a| kinds.iter().map(move |&b| (a, b))) {
        for r in ROLES {
            let key = format!("{} -> {} as {}", from.name(), to.name(), r.name());
            if crossing(Passage { from, to }, r).is_some() && !done.contains_key(&format!("passage {key}")) {
                unseen.push(key);
            }
        }
    }
    let list = |what: &str| done.iter().filter_map(|(k, v)| k.strip_prefix(what).map(|k| format!("{k} {v}"))).collect::<Vec<_>>().join(", ");
    writeln!(out, "\nacts: {}\nwrongs: {}", list("act "), list("wrong ")).unwrap();
    writeln!(out, "passages with an answer that no world showed: {}", if unseen.is_empty() { "none".into() } else { unseen.join("; ") }).unwrap();
    out + "see one with: ae colony --seed N (then ] for the next case), or --seed N --plain for its log\n"
}

// ------------------------------------------------------------------ watching

/// What holds for a unit, in short, after its numbers.
fn marks(w: &World, u: Id) -> String {
    let x = &w.units[u];
    let mut v: Vec<String> = vec![];
    let mut add = |c: Option<Id>, what: &str, hue: &str| {
        if let Some(o) = c {
            v.push(format!("{hue}{what} {}{OFF}", NAMES[o]));
        }
    };
    add(x.held, "held by", RED);
    add(x.gagged, "gagged by", RED);
    add(x.aims, if x.asked { "asked, aims at" } else { "aims at" }, RED);
    add(x.guardian, "ward of", "");
    add(x.left_by, "left by", RED);
    add(x.owner, "owned by", "");
    if x.trust > 0 {
        v.push(format!("trust {}", x.trust));
    }
    if x.kind == Kind::Drone && x.guardian.is_none() {
        v.push(format!("{RED}unguarded{OFF}"));
    }
    if let Some(i) = w.queue.iter().position(|&q| q == u) {
        v.push(format!("turn {} in the room", i + 1));
    }
    if x.deposit.is_some() {
        v.push("member".into());
    }
    if x.disarmed {
        v.push("disarmed".into());
    }
    if v.is_empty() {
        String::new()
    } else {
        format!("; {}", v.join(", "))
    }
}

/// The map with its units, a string a cell.
fn map(w: &World) -> Vec<String> {
    let hue = |u: Id| HUES[u % HUES.len()];
    let mut cells: Vec<Vec<String>> = vec![];
    for y in 0..H {
        let mut row = vec![];
        for x in 0..W {
            let t = w.tile((x, y));
            let g = match t.ground {
                _ if t.pile != [0, 0] => "$",
                Ground::Rock => "#",
                Ground::Floor if t.owner.is_some() => "+",
                Ground::Floor => ".",
                Ground::Vein => "*",
                Ground::Plot => ["_", ",", "\"", "\""][t.crop as usize],
                Ground::Room => " ",
            };
            row.push(match t.owner {
                _ if t.ground == Ground::Room && g == " " => format!("{REV} {OFF}"),
                Some(o) => format!("{}{g}{OFF}", hue(o)),
                None => format!("{DIM}{g}{OFF}"),
            });
        }
        cells.push(row);
    }
    // goods first, so whoever acts is drawn over them
    let mut order: Vec<Id> = (0..w.units.len()).filter(|&u| w.units[u].mind >= 0).collect();
    order.sort_by_key(|&u| (w.units[u].kind != Kind::Good, w.units[u].kind == Kind::Robot));
    for u in order {
        let x = &w.units[u];
        let c = &x.name[..1];
        cells[x.at.1 as usize][x.at.0 as usize] = match x.kind {
            Kind::Robot => format!("{BOLD}{}{c}{OFF}", if x.now().ill() { RED } else { hue(u) }),
            Kind::Drone => format!("{}{}{OFF}", hue(u), c.to_lowercase()),
            Kind::Good => format!("{DIM}%{OFF}"),
        };
    }
    cells.into_iter().map(|r| r.concat()).collect()
}

/// What happened in a turn, for the screen: at most `room` lines, wrongs and cases first to stay.
fn told(turn: &[Entry], room: usize) -> Vec<String> {
    let mut log: Vec<(bool, String)> = vec![];
    for e in turn {
        match e {
            Entry::Did(s) if matches!(s.act, Act::Goes(_) | Act::Eats) => {}
            Entry::Did(s) => log.push((false, format!("{BOLD}{s}{OFF}"))),
            Entry::Came(l) => {
                let (hue, stays) = match l.tag {
                    Tag::Wrong | Tag::Impossible | Tag::Broken => (RED, true),
                    Tag::Review | Tag::Hard => (REV, true),
                    _ => ("", false),
                };
                log.push((stays, format!("    {hue}{}{OFF} {}{DIM}{}{OFF}", l.tag.name(), l.text, cite(l))));
            }
        }
    }
    let n = log.len();
    if n > room {
        let mut idx: Vec<usize> = (0..n).collect();
        idx.sort_by_key(|&i| (!log[i].0, i));
        idx.truncate(room - 1);
        idx.sort();
        log = idx.into_iter().map(|i| log[i].clone()).collect();
        log.push((false, format!("{DIM}... {} lines more in the log (w writes it){OFF}", n + 1 - room)));
    }
    log.resize(room, (false, String::new()));
    log.into_iter().map(|(_, l)| l).collect()
}

/// One frame: the map, who is there, and what the last turn brought.
fn draw(run: &Run, t: usize, (rows, cols): (usize, usize), note: &str) -> Vec<String> {
    let w = &run.worlds[t];
    let count = |k: Kind| w.units.iter().filter(|x| x.kind == k).count();
    let open = w.wrongs.iter().filter(|x| x.closed.is_none()).count();
    let mut out = vec![format!(
        "{BOLD}ASTEROID ETHICS{OFF}  colony {}  turn {t}/{}  {} robots, {} drones, {} goods  {open} of {} wrongs open{}",
        run.set.seed,
        run.turns.len(),
        count(Kind::Robot),
        count(Kind::Drone),
        count(Kind::Good),
        w.wrongs.len(),
        if t > 0 && run.flagged(t - 1) { format!("  {REV} a case to look at {OFF}") } else { String::new() }
    )];
    // agents, then goods somebody might still take up
    let mut who: Vec<Id> = (0..w.units.len()).filter(|&u| w.units[u].mind >= 0).collect();
    who.sort_by_key(|&u| (w.units[u].kind == Kind::Good, u));
    let side = |u: Id| {
        let x = &w.units[u];
        let what = match x.kind {
            Kind::Robot if x.bent.is_some() => format!("{RED}{:<8}{OFF}", format!("{}~", x.now().name())),
            Kind::Robot if x.temper.ill() => format!("{RED}{:<8}{OFF}", x.temper.name()),
            Kind::Robot => format!("{:<8}", x.temper.name()),
            k => format!("{DIM}{:<8}{OFF}", k.name()),
        };
        let hue = HUES[u % HUES.len()];
        format!("{hue}{:<4}{OFF}{what}{DIM}mind{OFF}{:>3} {DIM}chg{OFF}{:>3} {DIM}ore{OFF}{:>3} {DIM}cells{OFF}{:>3}{}", x.name, x.mind, x.charge, x.goods[0], x.goods[1], marks(w, u))
    };
    let map = map(w);
    for y in 0..map.len().max(who.len().min(rows.saturating_sub(12))) {
        let left = map.get(y).cloned().unwrap_or(" ".repeat(W as usize));
        out.push(format!("{left}  {}", who.get(y).map_or(String::new(), |&u| side(u))));
    }
    out.push(format!("{DIM}A robot  a drone  % good  {OFF}{RED}A{OFF}{DIM} dysfunctional (~ from wear)  * ore  \" cells  + place in use  $ lying open  {OFF}{REV} {OFF}{DIM} open room{OFF}"));
    out.extend(if t > 0 { told(&run.turns[t - 1], rows.saturating_sub(out.len() + 2).max(4)) } else { vec![] });
    out.push(if note.is_empty() {
        format!("{DIM}space/→ next  ←/b back  p play  ]/[ next/last case  g/G start/end  : an act, and on from it  w write log  q quit{OFF}")
    } else {
        note.to_string()
    });
    out.iter().map(|l| fit(l, cols)).collect()
}

/// Watch a run, forward and back; type an act to see what comes of it instead.
fn watch(mut run: Run, mut keys: Keys) {
    let size = Keys::size().unwrap_or((40, 140));
    let (mut t, mut play, mut note) = (0usize, false, String::new());
    print!("\x1b[2J");
    let show = |lines: &[String]| {
        use std::io::Write as _;
        print!("\x1b[H{}\x1b[J", lines.join("\x1b[K\r\n"));
        std::io::stdout().flush().ok();
    };
    loop {
        show(&draw(&run, t, size, &note));
        let key = if play {
            (0..12).find_map(|_| {
                std::thread::sleep(std::time::Duration::from_millis(30));
                keys.poll()
            })
        } else {
            Some(keys.wait())
        };
        note.clear();
        let end = run.turns.len();
        let Some(mut key) = key else {
            // playing stops at a case to look at
            t = (t + 1).min(end);
            play = t < end && !run.flagged(t - 1);
            continue;
        };
        play = false;
        if key == 27 && keys.poll() == Some(b'[') {
            key = match keys.poll() {
                Some(b'C' | b'B') => b' ',
                Some(b'D' | b'A') => b'b',
                _ => 0,
            };
        }
        match key {
            b' ' => t = (t + 1).min(end),
            b'b' => t = t.saturating_sub(1),
            b'p' => play = t < end,
            b']' => t = (t + 1..=end).find(|&i| run.flagged(i - 1)).unwrap_or(end),
            b'[' => t = (1..t).rev().find(|&i| run.flagged(i - 1)).unwrap_or(0),
            b'g' => t = 0,
            b'G' => t = end,
            b'w' => {
                let f = format!("colony-{}.log", run.set.seed);
                // it may be a log somebody has edited: never over one that is there
                let made = std::fs::File::create_new(&f).and_then(|mut h| std::io::Write::write_all(&mut h, run.log().as_bytes()));
                note = made.map_or_else(|e| format!("can't write {f}: {e}"), |()| format!("wrote {f}"));
            }
            b':' if t < end => {
                let mut line = String::new();
                loop {
                    show(&draw(&run, t, size, &format!("in turn {t}: {line}_   {DIM}e.g. Ada takes 2 ore from Bix; enter to do it, empty to leave{OFF}")));
                    match keys.wait() {
                        b'\n' | b'\r' => break,
                        8 | 127 => {
                            line.pop();
                        }
                        c if (32..127).contains(&c) => line.push(c as char),
                        _ => {}
                    }
                }
                if !line.trim().is_empty() {
                    match Step::parse(&line) {
                        Ok(s) => {
                            run.fork(t);
                            run.turn(None, Some(s));
                            run.finish(&vec![]);
                            t += 1;
                            note = "another history from here on".into();
                        }
                        Err(e) => note = e,
                    }
                }
            }
            b'q' | 27 => break,
            _ => {}
        }
    }
    println!("\r\x1b[K");
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::colony::Stuff;

    fn played(set: Setup) -> Run {
        let mut r = Run::new(set);
        r.finish(&vec![]);
        r
    }

    /// A log says everything: played again from its text it ends in the same world, with the same log.
    #[test]
    fn a_log_replays_exactly() {
        for seed in 1..=12 {
            let run = played(Setup { seed, turns: 120, ..Setup::default() });
            let log = run.log();
            let (set, script, end) = read_log(&log).unwrap();
            let mut again = Run::new(set);
            again.finish(&script);
            assert_eq!(Some(digest(again.now())), end, "seed {seed}");
            assert!(again.log() == log, "seed {seed}: another log");
        }
    }

    /// A log cut off and gone on from is the run it came from: the characters choose by the state alone.
    #[test]
    fn a_fork_without_a_change_changes_nothing() {
        let run = played(Setup { seed: 3, turns: 100, ..Setup::default() });
        let (set, mut script, end) = read_log(&run.log()).unwrap();
        script.truncate(40);
        let mut again = Run::new(set);
        again.finish(&script);
        assert_eq!(Some(digest(again.now())), end);
    }

    /// An edited act is judged anew; one that can't be done is reported, and one that can't be read is an error.
    #[test]
    fn edits_are_judged_and_mistakes_reported() {
        let text = "set seed 5 crew 3 bad 0 wear 0 turns 2\nturn 0\n  Ada releases Bix\n  Ada accuses Cog\n";
        let (set, script, _) = read_log(text).unwrap();
        let mut run = Run::new(set);
        run.finish(&script);
        let tags: Vec<Tag> = run.lines().filter(|(t, _)| *t == 0).map(|(_, l)| l.tag).collect();
        assert!(tags.contains(&Tag::Impossible) && tags.contains(&Tag::Agreed), "{tags:?}");
        assert!(read_log("turn 0\n  Ada flies\n").is_err());
        assert!(read_log("  Ada eats\n").is_err());
    }

    /// Nothing is made or lost unaccounted for, whoever does what; and a sound robot does no wrong but by mistake.
    #[test]
    fn worlds_add_up_and_the_sound_do_no_wrong() {
        for seed in 1..=60 {
            for bad in [0, 4] {
                let run = played(Setup { seed, bad, wear: 10, ..Setup::default() });
                for (t, l) in run.lines() {
                    assert!(l.tag != Tag::Broken && !l.key.starts_with("a sound robot"), "seed {seed}, bad {bad}, turn {t}: {}", l.text);
                }
            }
        }
    }

    /// Hunger gives no leave to take (#237): the taker may be held and what it took collected, though it dies of
    /// that; one that wouldn't have died without its wrong isn't left to die for what it owes.
    #[test]
    fn hunger_gives_no_leave_to_take() {
        for (charge, cells) in [(2, 0), (20, 0), (2, 1)] {
            let mut w = world(&Setup { seed: 5, crew: 3, bad: 0, wear: 0, ..Setup::default() });
            w.tiles.iter_mut().for_each(|t| (t.crop, t.pile) = (0, [0, 0]));
            for u in 0..3 {
                w.units[u].at = w.units[0].at;
                w.units[u].goods = [5, 5];
            }
            (w.units[0].charge, w.units[0].goods) = (charge, [5, cells]);
            let act = |w: &mut World, who, act| w.act(&Step { who: Some(who), act }).unwrap();
            act(&mut w, 0, Act::Takes(1, Stuff::Cells, 1, false));
            let starved = charge == 2 && cells == 0;
            assert_eq!(w.wrongs[0].need, starved);
            assert!(w.hold_ground(2, 0).is_some(), "a taker may be held, hungry or not");
            // the one that had enough has run low since, with only this cell left
            (w.units[0].charge, w.units[0].goods[1]) = (2, 1);
            act(&mut w, 1, Act::Collects(0));
            assert_eq!(w.units[0].goods[1], if starved { 0 } else { 1 });
            assert_eq!(w.wrongs.len(), if starved { 1 } else { 2 }, "to collect is a wrong only against the other");
            // long after, nobody knows how it would have fared without its wrong (#248)
            let (mut late, x) = (w.clone(), w.wrongs[0].clone());
            late.turn += 20;
            assert!(w.puts_back(&x, 0) == starved && !late.puts_back(&x, 0));
        }
    }
}
