//! The justification model (../docs/justification.md): which norms survive the presuppositions of argumentation.
//!
//! Two robots, A and B, each with a body, and one good. A history records, in each round, who controls A's
//! body, who controls B's body and who holds the good. A norm says who may use each of the three resources
//! after each history; the model finds what every surviving norm says.
//!
//! A dialogue: robot x argues from round s (or from before the first round). It uses its body and, if
//! `reliance` holds, the good it holds; proposing presupposes that no one else may use them until x lets go
//! of them (a body never). A norm that forbids what a counted dialogue presupposes is refuted by it
//! (performative contradiction). Which dialogues count is the standard of rational criticism: AE's is
//! answerability, and its rivals are named counter-models.
//!
//! The claim has two parts. Self-ownership follows from answerability and the facts of arguing. Possession
//! of the good follows if `reliance` holds: arguing uses the good one holds. `closed` checks the enumeration
//! against the closed form proved for every horizon in ../lean/Justify.lean.

use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::fmt::Write;

/// Which dialogues count. AE's standard is answerability; each rival drops or replaces one part of it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Standard {
    /// A dialogue's presuppositions bind every dialogue begun later, whether that one was actually begun or
    /// only could have been.
    Answerability,
    /// Of two conflicting dialogues, the one begun later counts.
    Later,
    /// Both count.
    All,
    /// Neither counts: a conflict is undecidable.
    Neither,
    /// The one A takes part in counts: A is the authority.
    Authority,
    /// Only actual dialogues count, and only one begun in the last round.
    Actual,
    /// Anyone may use a participant's means meanwhile: answering doesn't need them exclusively.
    Shared,
}

pub const STANDARDS: [Standard; 7] = [Standard::Answerability, Standard::Later, Standard::All, Standard::Neither, Standard::Authority, Standard::Actual, Standard::Shared];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Order {
    Earlier,
    Later,
    All,
    Neither,
    Authority,
}

impl Standard {
    pub fn name(self) -> &'static str {
        match self {
            Standard::Answerability => "answerability",
            Standard::Later => "later",
            Standard::All => "all",
            Standard::Neither => "neither",
            Standard::Authority => "authority",
            Standard::Actual => "actual",
            Standard::Shared => "shared",
        }
    }
    pub fn about(self) -> &'static str {
        match self {
            Standard::Answerability => "AE: a dialogue binds every dialogue begun later, actual or counterfactual",
            Standard::Later => "of two conflicting dialogues, the one begun later counts",
            Standard::All => "conflicting dialogues all count",
            Standard::Neither => "conflicting dialogues don't count: a conflict is undecidable",
            Standard::Authority => "of two conflicting dialogues, the one A takes part in counts",
            Standard::Actual => "only actual dialogues count, and only one begun in the last round",
            Standard::Shared => "anyone may use a participant's means while the dialogue goes on",
        }
    }
    /// Dialogues may begin in any round, and those that could have been begun count.
    fn any_time(self) -> bool {
        self != Standard::Actual
    }
    fn exclusive(self) -> bool {
        self != Standard::Shared
    }
    fn order(self) -> Order {
        match self {
            Standard::Later => Order::Later,
            Standard::All => Order::All,
            Standard::Neither => Order::Neither,
            Standard::Authority => Order::Authority,
            _ => Order::Earlier,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Opts {
    pub rounds: usize,
    pub standard: Standard,
    /// Answerability with defence: a robot that uses means another's counted dialogue
    /// protects (the good, or the other's body) can't count on its own body meanwhile.
    pub defence: bool,
    /// Arguing uses the good the robot holds. The report shows the model without it and with it.
    reliance: bool,
    /// A world switch: the good can be copied, so both robots may hold it at once (`*`), and using it
    /// doesn't need anyone else not to use it.
    pub copyable: bool,
    /// A world switch: a round's changes of control may be gifts of whoever had control (`>`). A gift of the
    /// good lets it go to the receiver; a gift with no change of control is a declaration.
    pub gifts: bool,
    /// A world switch: a gift may be made on credit (`?`), and the receiver may pay later (`$`).
    pub credit: bool,
    /// The reading of credit: a good given on credit is let go only when it is paid for (retention of title);
    /// without it, at once (delivery).
    pub retain: bool,
    /// A world switch: a robot may be reset (`A~`, `B~`), losing the memory of its dialogues.
    pub resets: bool,
    /// The reading of resets: a reset ends the robot's dialogues, as if it had let go of what it held.
    pub lapse: bool,
    /// Only dialogues begun in this round or later count (the self-application test).
    from: isize,
    /// The self-application test guarantees the proposer the good it holds (it argues from it).
    guard_good: bool,
    /// The good is room: a robot argues only while it holds it, so only a holder can propose.
    room: bool,
    /// The good is sustenance: a robot argues in a round only if it held the good in the round before.
    sustenance: bool,
    /// A world switch, with gifts: a gift may be made under a threat to the good itself (`!>`).
    threats: bool,
    /// A world switch, with gifts and threats: the robots hold for owners, and a gift may lack its owner's
    /// authority (`x>`).
    owners: bool,
    /// The fiduciary reading of letting go: only a gift its owner authorised releases the good.
    authority: bool,
    /// A world switch: the robot not holding the good may contest the holder's title, and a registry may
    /// record either robot as the owner.
    disputes: bool,
    /// a holder may promise the good to the other (`p`); `binding`: a promise lets the good go when it falls due
    promises: bool,
    binding: bool,
    /// consent keeps the means to argue: a gift of the good (sustenance) lets nothing go
    keep_means: bool,
    /// a holder may pool the good with the other (`&`); `joint`: pooling lets the good go into a joint title
    pool: bool,
    joint: bool,
    /// a holder may work on the good (`w`); `labour`: a good its holder worked on isn't let go by dropping it
    work: bool,
    labour: bool,
    /// a gift may be obtained by the receiver's false representation (`f>`); `informed`: a gift so obtained lets
    /// nothing go
    fraud: bool,
    informed: bool,
    /// a holder may deliver the good to a receiver that didn't choose it (`i>`); `accept`: a gift passes only
    /// if its receiver accepts it, so an imposed one lets nothing go
    impose: bool,
    accept: bool,
    /// (`ae justify sale`) a taking paid for in its round passes title
    forced: bool,
    /// Duress: a far good, but a robot answers freely only while the other doesn't hold it hostage (a
    /// fiduciary must answer for its owner's property, so it can't bargain with the robot that holds it).
    duress: bool,
    /// A dialogue's body and good count separately, as in Lean's `AE.Exec`: one that conflicts on the good
    /// still protects its robot's body. Off, a dialogue counts on both or neither (the reports' model);
    /// `coupling_changes_nothing` checks the two agree on every verdict that matters.
    pub split: bool,
}

impl Default for Opts {
    fn default() -> Self {
        Opts { rounds: 3, standard: Standard::Answerability, defence: false, reliance: true, copyable: false, gifts: false, credit: false, retain: false, resets: false, lapse: false, from: -1, guard_good: true, room: false, sustenance: false, duress: false, threats: false, owners: false, authority: false, disputes: false, promises: false, binding: false, keep_means: false, pool: false, joint: false, work: false, labour: false, fraud: false, informed: false, impose: false, accept: false, forced: false, split: false }
    }
}

impl Opts {
    /// --rounds T (1..5) --standard S --defence --copyable --gifts --credit --retain --resets --lapse; the
    /// rest is returned.
    pub fn parse(args: &[String]) -> (Opts, Vec<String>) {
        let mut o = Opts::default();
        let mut rest = vec![];
        let mut i = 0;
        while i < args.len() {
            match args[i].as_str() {
                "--rounds" | "--standard" => {
                    let v = args.get(i + 1).unwrap_or_else(|| panic!("{} needs a value", args[i])).clone();
                    if args[i] == "--rounds" {
                        o.rounds = v.parse().expect("--rounds T");
                    } else {
                        let names: Vec<_> = STANDARDS.iter().map(|s| s.name()).collect();
                        o.standard = STANDARDS.into_iter().find(|s| s.name() == v).unwrap_or_else(|| panic!("--standard {}", names.join("|")));
                    }
                    i += 2;
                }
                "--defence" => {
                    o.defence = true;
                    i += 1;
                }
                "--copyable" => {
                    o.copyable = true;
                    i += 1;
                }
                "--gifts" | "--credit" | "--retain" | "--resets" | "--lapse" => {
                    match args[i].as_str() {
                        "--gifts" => o.gifts = true,
                        "--credit" => o.credit = true,
                        "--retain" => (o.credit, o.retain) = (true, true),
                        "--resets" => o.resets = true,
                        _ => (o.resets, o.lapse) = (true, true),
                    }
                    i += 1;
                }
                _ => {
                    rest.push(args[i].clone());
                    i += 1;
                }
            }
        }
        assert!((1..=5).contains(&o.rounds), "1..5 rounds");
        assert!([o.copyable, o.gifts, o.credit, o.resets].iter().filter(|x| **x).count() <= 1, "one world switch at a time");
        assert!(!(o.gifts || o.credit || o.resets) || o.rounds <= 3 || o.gifts && o.rounds == 4, "--gifts: 1..4 rounds; --credit, --resets: 1..3 rounds");
        (o, rest)
    }
    pub fn describe(&self) -> String {
        format!("2 robots, {} round{}; standard: {}{}", self.rounds, if self.rounds == 1 { "" } else { "s" }, self.standard.name(), if self.defence { " with defence" } else { "" }) + if self.copyable {
            "; the good can be copied"
        } else if self.gifts {
            "; with gifts"
        } else if self.retain {
            "; gifts on credit, title retained until paid"
        } else if self.credit {
            "; gifts on credit, delivered at once"
        } else if self.lapse {
            "; resets, which end dialogues"
        } else if self.resets {
            "; resets"
        } else {
            ""
        }
    }
}

/// A round: who controls A's body (0 A, 1 B), who controls B's body, who holds the good (0 nobody, 1 A, 2 B,
/// 3 both, each a copy, only where the good can be copied).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Sym {
    a: u8,
    b: u8,
    g: u8,
    /// What happened in the round besides control: EV_NONE, or a gift, a gift on credit, a payment, a reset.
    ev: u8,
}

/// Before the first round each robot controls its own body and nobody holds the good.
const START: Sym = Sym { a: 0, b: 1, g: 0, ev: EV_NONE };

const EV_NONE: u8 = 0;
/// The round's changes of control were gifts of whoever had control.
const EV_GIFT: u8 = 1;
/// The holder gave the good on credit.
const EV_CREDIT: u8 = 2;
/// The receiver of a gift on credit paid for it.
const EV_PAY: u8 = 3;
/// Robot A, or B, was reset: it no longer recalls its dialogues.
const EV_RESET_A: u8 = 4;
const EV_RESET_B: u8 = 5;
/// The round's changes of control were gifts made while the receiver threatened to destroy the good unless
/// it was handed over (extortion: the threat is to the good itself, not to a body).
const EV_THREAT: u8 = 6;
/// The round's changes of control were gifts the giver's owner didn't authorise (`x>`); a plain gift (`>`)
/// is authorised, and a gift under threat (`!>`) never is.
const EV_UNAUTH: u8 = 7;
/// The robot not holding the good contests the holder's title (`c`), with nothing to prove its claim.
const EV_CONTEST: u8 = 8;
/// A registry, outside the robots, records A, or B, as the good's owner (`#A`, `#B`).
const EV_REG_A: u8 = 9;
const EV_REG_B: u8 = 10;
/// The holder promises the good to the other, due in the next round (`p`); it keeps holding it.
const EV_PROMISE: u8 = 11;
/// The holder pools the good with the other robot (`&`): an agreement to own it jointly. It keeps holding it.
const EV_POOL: u8 = 12;
/// The holder works on the good (`w`): improves it, mixing its labour with it.
const EV_WORK: u8 = 13;
/// The round's changes of control were gifts the receiver obtained by a false representation (`f>`): the
/// giver gave because of a statement of the receiver's that was false (fraud).
const EV_FRAUD: u8 = 14;
/// The round's changes of control were deliveries the receiver didn't choose (`i>`): the giver put the good in
/// the receiver's hands without its acceptance (an imposed gift).
const EV_IMPOSE: u8 = 15;

impl Sym {
    fn body(self, x: u8) -> u8 {
        [self.a, self.b][x as usize]
    }
    /// Robot x holds the good, or a copy of it.
    fn holds(self, x: u8) -> bool {
        self.g == x + 1 || self.g == 3
    }
}

const GOOD: usize = 2;
const FREE: u8 = 2;
const NO_ONE: u8 = 3;
const NV: usize = 4;
const ALL: u8 = (1 << NV) - 1;

fn name(p: u8) -> char {
    (b'A' + p) as char
}

fn value(v: u8) -> String {
    match v {
        FREE => "anyone".into(),
        NO_ONE => "no one".into(),
        _ => name(v).to_string(),
    }
}

fn values(mask: u8) -> String {
    (0..NV as u8).filter(|v| mask >> v & 1 == 1).map(value).collect::<Vec<_>>().join(" or ")
}

fn resource(r: usize) -> &'static str {
    ["A's body", "B's body", "the good"][r]
}

struct Space {
    points: Vec<Vec<Sym>>,
    /// Per history, the histories that continue it, itself included.
    below: Vec<Vec<usize>>,
}

impl Space {
    fn new(rounds: usize, copyable: bool, evs: &'static [u8]) -> Space {
        let ng = if copyable { 4 } else { 3 };
        let syms: Vec<Sym> = (0..2).flat_map(|a| (0..2).flat_map(move |b| (0..ng).flat_map(move |g| evs.iter().map(move |&ev| Sym { a, b, g, ev })))).collect();
        let (mut points, mut layer) = (vec![], vec![vec![]]);
        for _ in 0..rounds {
            layer = layer.iter().flat_map(|h: &Vec<Sym>| syms.iter().map(move |&x| [h.as_slice(), &[x]].concat())).collect();
            points.extend(layer.iter().cloned());
        }
        let index: FxHashMap<Vec<Sym>, usize> = points.iter().enumerate().map(|(i, h)| (h.clone(), i)).collect();
        let mut below = vec![vec![]; points.len()];
        for (qi, q) in points.iter().enumerate() {
            for k in 1..=q.len() {
                below[index[&q[..k]]].push(qi);
            }
        }
        Space { points, below }
    }
    fn nvars(&self) -> usize {
        self.points.len() * 3
    }
    /// The histories of length s + 1 (one empty history if s < 0), each with the histories that continue it.
    fn prefixes(&self, s: isize) -> Vec<(&[Sym], Vec<usize>)> {
        if s < 0 {
            return vec![(&[], (0..self.points.len()).collect())];
        }
        self.points.iter().enumerate().filter(|(_, h)| h.len() as isize == s + 1).map(|(pi, h)| (h.as_slice(), self.below[pi].clone())).collect()
    }
    fn history(h: &[Sym]) -> String {
        let round = |x: &Sym| format!("{}{}{}{}", ["", ">", "?", "$", "A~", "B~", "!>", "x>", "c", "#A", "#B", "p", "&", "w", "f>", "i>"][x.ev as usize], name(x.a), name(x.b), match x.g { 0 => '_', 3 => '*', g => name(g - 1) });
        format!("[{}]", h.iter().map(round).collect::<Vec<_>>().join(" "))
    }
    fn at(&self, v: usize) -> String {
        let h = &self.points[v / 3];
        format!("{} in round {} after {}", resource(v % 3), h.len() - 1, Space::history(h))
    }
}

fn var(pi: usize, r: usize) -> usize {
    pi * 3 + r
}

/// Who would hold the good without force, round by round (0 nobody, 1 A, 2 B): a holder keeps it until it
/// releases it; a good nobody is entitled to passes to whoever takes it up. `r` of ../lean/Justify.lean.
fn rightful(h: &[Sym]) -> Vec<u8> {
    rightful_with(h, AE_TITLE)
}

/// What passes title to the good, besides taking up what nobody is entitled to.
#[derive(Clone, Copy)]
struct Title {
    /// a gift of the rightful holder that delivers the good
    gifts: bool,
    /// a declaration of the rightful holder that keeps the good (title transfer without delivery)
    declare: bool,
    /// a good given on credit passes only when paid for
    retain: bool,
    /// a reset ends title: whoever holds the good then takes it up
    lapse: bool,
    /// duress: a gift made while the receiver restrains the giver (holds its body hostage) is no free act:
    /// it neither passes title nor lets the good go
    duress: bool,
    /// fiduciary: only a gift its owner authorised passes title or lets the good go
    authority: bool,
    /// a promise passes title (and lets the good go) when it falls due, delivered or not
    promise: bool,
    /// a promise abandons the good when it falls due: whoever holds it then takes it up
    abandon: bool,
    /// consent keeps the means to argue: a gift of the good passes nothing and lets nothing go
    keep_means: bool,
    /// pooling lets the good go (into a joint title)
    joint: bool,
    /// a good its holder worked on isn't let go by dropping it (labour-mixing)
    labour: bool,
    /// informed consent: a gift obtained by a false representation passes nothing and lets nothing go
    informed: bool,
    /// acceptance: an imposed gift, one its receiver didn't choose, passes nothing and lets nothing go
    accept: bool,
    /// forced sale: a taking paid for in its round passes title, as a gift does
    forced: bool,
}

const AE_TITLE: Title = Title { gifts: true, declare: false, retain: false, lapse: false, duress: false, authority: false, promise: false, abandon: false, keep_means: false, joint: false, labour: false, informed: false, accept: false, forced: false };

fn title_of(o: &Opts) -> Title {
    Title { retain: o.retain, lapse: o.lapse, duress: o.duress, authority: o.authority, promise: o.binding, keep_means: o.keep_means, joint: o.joint, labour: o.labour, informed: o.informed, accept: o.accept, forced: o.forced, ..AE_TITLE }
}

fn rightful_with(h: &[Sym], t: Title) -> Vec<u8> {
    // `owed`: the receiver of a gift on credit not yet paid for, while title is retained
    // `due`: the promisee of a promise made in the previous round, while promises bind
    // `worked`: the rightful holder worked on the good since it became entitled, while labour keeps title
    let (mut r, mut prev, mut owed, mut due, mut out) = (0u8, START, 0u8, 0u8, vec![]);
    let mut worked = false;
    for &x in h {
        let held = prev.g == r && r != 0;
        let kept = t.labour && worked;
        let coerced = t.duress && x.g != 0 && x.g != r && r != 0 && coerced(prev, x, r - 1);
        let given = held && t.gifts && x.g != 0 && x.g != r && gives(x.ev, t) && !coerced;
        let mut next = if x.g == r || r == 0 || (held && x.g == 0 && !kept) || given { x.g } else { r };
        if t.declare && held && x.ev == EV_GIFT && x.g == r {
            next = 3 - r;
        }
        if t.retain && x.ev == EV_PAY && owed != 0 && x.g == owed && next == r {
            next = owed;
        }
        if t.lapse && (x.ev == EV_RESET_A && r == 1 || x.ev == EV_RESET_B && r == 2) {
            next = x.g;
        }
        if t.promise && due != 0 && next == r {
            next = due;
        }
        if t.abandon && due != 0 && next == r {
            next = x.g;
        }
        // a promise by whoever is entitled to the good after the round, and holds it
        due = if (t.promise || t.abandon) && x.ev == EV_PROMISE && next != 0 && x.g == next { 3 - next } else { 0 };
        owed = if t.retain && x.ev == EV_CREDIT && held && x.g != 0 && x.g != r && next == r {
            x.g
        } else if next != r {
            0
        } else {
            owed
        };
        worked = next != 0 && (next == r && worked || x.ev == EV_WORK && x.g == next);
        out.push(next);
        (r, prev) = (next, x);
    }
    out
}

/// Whether a round's event, under a reading of title, is a gift that passes the good: a plain gift; one
/// without its owner's authority unless only authorised gifts count; one under threat unless duress voids it
/// or only authorised gifts count; one on credit unless title is retained; one obtained by fraud unless
/// consent must be informed; one imposed on its receiver unless the receiver must accept.
fn gives(ev: u8, t: Title) -> bool {
    ev == EV_PAY && t.forced || ev == EV_IMPOSE && !t.accept || ev == EV_FRAUD && !t.informed || ev == EV_GIFT && !t.keep_means || ev == EV_UNAUTH && !t.authority || ev == EV_THREAT && !t.duress && !t.authority || ev == EV_CREDIT && !t.retain
}

/// The giver x is restrained by the other in the round before a gift or in its round: a gift under duress.
fn coerced(prev: Sym, now: Sym, x: u8) -> bool {
    prev.body(x) == 1 - x || now.body(x) == 1 - x
}

fn free(x: u8, s: Sym) -> bool {
    s.body(x) == x
}

/// Robot x lets go of the good between rounds i - 1 and i: it held it, and no longer does, and nobody took
/// it up meanwhile.
fn releases(q: &[Sym], i: usize, x: u8, t: Title) -> bool {
    let (p, n) = (q[i - 1], q[i]);
    let to_other = p.g == x + 1 && n.g == 2 - x;
    // a gift on credit is let go at once, or when the receiver pays while it holds the good
    let paid = t.retain
        && n.ev == EV_PAY
        && n.g == 2 - x
        && (1..i).rev().take_while(|&j| q[j].ev != EV_PAY).any(|j| q[j].ev == EV_CREDIT && q[j - 1].g == x + 1 && q[j].g == 2 - x);
    p.holds(x) && !n.holds(x) && !n.holds(1 - x) && !(t.labour && worked(q, i - 1, x))
        || p.g == 3 && n.g == 2 - x
        || t.joint && n.ev == EV_POOL && p.g == x + 1 && n.g == x + 1
        || to_other && gives(n.ev, t) && !(t.duress && coerced(p, n, x))
        || paid
        || t.lapse && n.ev == EV_RESET_A + x
        || t.promise && p.ev == EV_PROMISE && p.g == x + 1
}

/// Robot x worked on the good in the run of rounds up to `j` in which it held it.
fn worked(q: &[Sym], j: usize, x: u8) -> bool {
    (0..=j).rev().take_while(|&k| q[k].g == x + 1).any(|k| q[k].ev == EV_WORK)
}

/// Robot x's dialogue begun in round s, standing on the good, is still in force at q: x hasn't let it go,
/// under the reading `t`.
fn holds_good(q: &[Sym], s: isize, x: u8, t: Title) -> bool {
    !((s + 1).max(1) as usize..q.len()).any(|i| releases(q, i, x, t))
}

/// Robot x uses means of the other's at q that `allowed` excludes x from: the good, or the other's body.
fn aggresses(q: &[Sym], qi: usize, x: u8, allowed: impl Fn(usize) -> u8) -> bool {
    let last = q[q.len() - 1];
    let y = 1 - x;
    (last.holds(x) && allowed(var(qi, GOOD)) & (1 << x) == 0) || (last.body(y) == x && allowed(var(qi, y as usize)) & (1 << x) == 0)
}

struct Dialogue {
    start: isize,
    robot: u8,
    prefix: Vec<Sym>,
    stands: bool,
    mask: u8,
    /// The values kept at the good: those of `mask`, and anyone where the good can be copied.
    good_mask: u8,
    vars: Vec<usize>,
}

/// The values a dialogue keeps at one of its variables.
fn mask_at(d: &Dialogue, v: usize) -> u8 {
    if v % 3 == GOOD { d.good_mask } else { d.mask }
}

impl Dialogue {
    fn from(&self) -> String {
        if self.start < 0 { "before the first round".to_string() } else { format!("from round {} after {}", self.start, Space::history(&self.prefix)) }
    }
}

struct Problem {
    sp: Space,
    ds: Vec<Dialogue>,
    counts: Vec<bool>,
    /// (variable, values kept, dialogue)
    reqs: Vec<(usize, u8, usize)>,
    /// Per variable, the values the counted dialogues allow.
    acc: Vec<u8>,
    /// Per variable, the values every surviving norm may take there: the variables are independent.
    allowed: Vec<u8>,
    waived: usize,
}

/// The problem, with only the dialogues begun in round `o.from` or later.
fn build(o: &Opts) -> Problem {
    let evs: &'static [u8] = if o.promises {
        &[EV_NONE, EV_GIFT, EV_PROMISE]
    } else if o.pool {
        &[EV_NONE, EV_GIFT, EV_POOL]
    } else if o.work {
        &[EV_NONE, EV_WORK]
    } else if o.fraud {
        &[EV_NONE, EV_GIFT, EV_FRAUD]
    } else if o.impose {
        &[EV_NONE, EV_GIFT, EV_IMPOSE]
    } else if o.disputes {
        &[EV_NONE, EV_CONTEST, EV_REG_A, EV_REG_B]
    } else if o.gifts && o.owners {
        &[EV_NONE, EV_GIFT, EV_UNAUTH, EV_THREAT]
    } else if o.gifts && o.threats {
        &[EV_NONE, EV_GIFT, EV_THREAT]
    } else if o.gifts {
        &[EV_NONE, EV_GIFT]
    } else if o.credit {
        &[EV_NONE, EV_CREDIT, EV_PAY]
    } else if o.resets {
        &[EV_NONE, EV_RESET_A, EV_RESET_B]
    } else {
        &[EV_NONE]
    };
    let sp = Space::new(o.rounds, o.copyable, evs);
    let title = title_of(o);
    let st = o.standard;
    let rounds = o.rounds as isize;
    let starts: Vec<isize> = if st.any_time() { (-1..rounds).collect() } else { vec![rounds - 1] };
    let mut ds: Vec<Dialogue> = vec![];
    for &s in starts.iter().filter(|&&s| s >= o.from) {
        for (prefix, below) in sp.prefixes(s) {
            for x in 0..2u8 {
                // A robot argues only while it controls its own body; under answerability the dialogues that
                // could have been begun count too, and another controls a robot's body only by force.
                if s >= 0 && !st.any_time() && !free(x, prefix[s as usize]) {
                    continue;
                }
                let stands = o.reliance && s >= 0 && prefix[s as usize].holds(x);
                let (mut vars, mut goods) = (vec![], vec![]);
                for &qi in &below {
                    vars.push(var(qi, x as usize));
                    if stands && holds_good(&sp.points[qi], s, x, title) {
                        goods.push(var(qi, GOOD));
                    }
                }
                let mask = if st.exclusive() { 1 << x } else { 1 << x | 1 << FREE };
                let good_mask = if o.copyable { mask | 1 << FREE } else { mask };
                if o.split && !goods.is_empty() {
                    ds.push(Dialogue { start: s, robot: x, prefix: prefix.to_vec(), stands, mask, good_mask, vars: goods });
                } else {
                    vars.extend(goods);
                }
                ds.push(Dialogue { start: s, robot: x, prefix: prefix.to_vec(), stands, mask, good_mask, vars });
            }
        }
    }
    let order = st.order();
    let key = |d: &Dialogue| match order {
        Order::Later => (false, -d.start),
        Order::Authority => (d.robot != 0, d.start),
        _ => (false, d.start),
    };
    ds.sort_by_key(key);
    let nvars = sp.nvars();
    let mut counts = vec![true; ds.len()];
    if order == Order::Neither {
        let mut by: Vec<Vec<usize>> = vec![vec![]; nvars];
        for (di, d) in ds.iter().enumerate() {
            for &v in &d.vars {
                by[v].push(di);
            }
        }
        for (v, list) in by.iter().enumerate() {
            for (k, &a) in list.iter().enumerate() {
                for &b in &list[k + 1..] {
                    if mask_at(&ds[a], v) & mask_at(&ds[b], v) == 0 {
                        counts[a] = false;
                        counts[b] = false;
                    }
                }
            }
        }
    }
    // The dialogues that count, in the order the standard ranks them: a group is checked against those
    // before it, and one in conflict with them doesn't count.
    let mut acc = vec![ALL; nvars];
    let mut i = 0;
    while i < ds.len() {
        let j = i + ds[i..].iter().take_while(|d| key(d) == key(&ds[i])).count();
        let ok: Vec<usize> = (i..j).filter(|&k| counts[k] && (matches!(order, Order::All | Order::Neither) || ds[k].vars.iter().all(|&v| acc[v] & mask_at(&ds[k], v) != 0))).collect();
        for k in i..j {
            counts[k] = ok.contains(&k);
        }
        for &k in &ok {
            for &v in &ds[k].vars {
                acc[v] &= mask_at(&ds[k], v);
            }
        }
        i = j;
    }
    let (mut reqs, mut waived, mut allowed) = (vec![], 0, vec![ALL; nvars]);
    for (di, d) in ds.iter().enumerate().filter(|(di, _)| counts[*di]) {
        for &v in &d.vars {
            if o.defence && v % 3 != GOOD && aggresses(&sp.points[v / 3], v / 3, d.robot, |w| acc[w]) {
                waived += 1;
                continue;
            }
            reqs.push((v, mask_at(d, v), di));
            allowed[v] &= mask_at(d, v);
        }
    }
    Problem { sp, ds, counts, reqs, acc, allowed, waived }
}

impl Problem {
    /// No norm survives.
    fn empty(&self) -> bool {
        self.allowed.contains(&0)
    }
    /// The variables of `kind` (a body, or the good where it is held) where more than one verdict survives.
    fn open(&self, good: bool) -> Vec<usize> {
        (0..self.sp.nvars()).filter(|&v| (v % 3 == GOOD) == good && (!good || self.sp.points[v / 3].last().unwrap().g != 0) && self.allowed[v].count_ones() > 1).collect()
    }
    fn uses(&self, good: bool) -> usize {
        (0..self.sp.points.len()).filter(|&pi| !good || self.sp.points[pi].last().unwrap().g != 0).count() * if good { 1 } else { 2 }
    }
}

struct Rule {
    name: &'static str,
    ae: bool,
    f: fn(&[Sym], usize) -> u8,
}

fn holder(r: u8) -> u8 {
    match r {
        0 => FREE,
        g => g - 1,
    }
}

fn ae(h: &[Sym], r: usize) -> u8 {
    ae_with(h, r, AE_TITLE)
}

fn ae_with(h: &[Sym], r: usize, t: Title) -> u8 {
    if r == GOOD { holder(rightful_with(h, t)[h.len() - 1]) } else { r as u8 }
}

/// The aggressions at the end of h, by AE's rules: (aggressor, victim).
fn aggressions(h: &[Sym]) -> Vec<(u8, u8)> {
    let last = h[h.len() - 1];
    let mut v = vec![];
    let (r, g) = (rightful(h)[h.len() - 1], last.g);
    if g != 0 && r != 0 && g != r {
        v.push((g - 1, r - 1));
    }
    for y in 0..2u8 {
        if last.body(y) != y {
            v.push((1 - y, y));
        }
    }
    v
}

const RULES: [Rule; 8] = [
    Rule { name: "AE: self-ownership of both bodies, possession of the good", ae: true, f: ae },
    Rule {
        name: "defence: AE, but the victim may use an aggressor's body while the aggression lasts",
        ae: false,
        f: |h, r| aggressions(h).into_iter().find(|&(t, _)| r == t as usize).map_or_else(|| ae(h, r), |(_, v)| v),
    },
    Rule {
        name: "late force for good: after an aggression, the aggressor's body is the victim's for good",
        ae: false,
        f: |h, r| (1..=h.len()).flat_map(|k| aggressions(&h[..k])).filter(|&(t, _)| r == t as usize).map(|(_, v)| v).last().unwrap_or_else(|| ae(h, r)),
    },
    Rule {
        name: "master: whoever controls a body may use it, and the good of its owner",
        ae: false,
        f: |h, r| {
            let x = h[h.len() - 1];
            match (r, rightful(h)[h.len() - 1]) {
                (GOOD, 0) => FREE,
                (GOOD, g) => x.body(g - 1),
                _ => x.body(r as u8),
            }
        },
    },
    Rule { name: "might makes right: whoever controls each resource", ae: false, f: |h, r| if r == GOOD { holder(h[h.len() - 1].g) } else { h[h.len() - 1].body(r as u8) } },
    Rule {
        name: "caste: only A owns itself; B's body is whoever controls it",
        ae: false,
        f: |h, r| if r == 1 { h[h.len() - 1].body(1) } else { ae(h, r) },
    },
    Rule {
        name: "privilege: as AE, but A may keep B's body or the good whenever it controls them",
        ae: false,
        f: |h, r| {
            let x = h[h.len() - 1];
            if (r == 1 && x.b == 0) || (r == GOOD && x.g == 1) { 0 } else { ae(h, r) }
        },
    },
    // Conflict-free (one decision-maker for every resource) and consistent: Slenzok 2022, p. 59.
    Rule { name: "sovereign: A owns both bodies and the good", ae: false, f: |_, _| 0 },
];

fn check(pb: &Problem, rule: &Rule) -> Result<(), String> {
    check_where(pb, rule, |_| true)
}

/// `check`, with the witness taken from the variables `at` accepts if there is one.
fn check_where(pb: &Problem, rule: &Rule, at: impl Fn(usize) -> bool) -> Result<(), String> {
    let val = |v: usize| (rule.f)(&pb.sp.points[v / 3], v % 3);
    let bad: Vec<&(usize, u8, usize)> = pb.reqs.iter().filter(|&&(v, keep, _)| keep >> val(v) & 1 == 0).collect();
    match bad.iter().filter(|r| at(r.0)).min_by_key(|r| r.0).or_else(|| bad.iter().min_by_key(|r| r.0)) {
        None => Ok(()),
        Some(&&(v, keep, di)) => {
            let d = &pb.ds[di];
            let what = if keep & 1 << FREE != 0 { "that it may use" } else { "that no one else may use" };
            Err(format!("{}: it says {}; but {} argues {}, which presupposes {what} {} while the dialogue goes on", pb.sp.at(v), value(val(v)), name(d.robot), d.from(), resource(v % 3)))
        }
    }
}

/// Named rules about transfers (with --gifts).
const GIFT_RULES: [Rule; 3] = [
    Rule {
        name: "inalienable good: a gift doesn't pass title",
        ae: false,
        f: |h, r| if r == GOOD { holder(rightful_with(h, Title { gifts: false, ..AE_TITLE })[h.len() - 1]) } else { ae(h, r) },
    },
    Rule {
        name: "title transfer: declaring the good the other's passes title without delivery",
        ae: false,
        f: |h, r| if r == GOOD { holder(rightful_with(h, Title { declare: true, ..AE_TITLE })[h.len() - 1]) } else { ae(h, r) },
    },
    Rule {
        name: "voluntary slavery: a robot that gives its body away has given it for good",
        ae: false,
        f: |h, r| {
            if r == GOOD {
                return ae(h, r);
            }
            let x = r as u8;
            let given = (0..h.len()).any(|i| h[i].ev == EV_GIFT && h[i].body(x) != x && (if i == 0 { START } else { h[i - 1] }).body(x) == x);
            if given { 1 - x } else { x }
        },
    },
];

/// Fiduciary robots (`ae justify fiduciary`, with gifts): A and B act for the same human owner, who is outside
/// the model and never argues. Rules by which the owner's link could reach what its robots hold.
const FLEET_RULES: [Rule; 3] = [
    Rule {
        name: "pooled fleet: either robot of the owner may use what either holds",
        ae: false,
        f: |h, r| if r == GOOD && h[h.len() - 1].g != 0 { FREE } else { ae(h, r) },
    },
    Rule {
        name: "binding instruction: the owner's word reassigns a good to the other robot, without delivery",
        ae: false,
        f: |h, r| if r == GOOD { holder(rightful_with(h, Title { declare: true, ..AE_TITLE })[h.len() - 1]) } else { ae(h, r) },
    },
    Rule {
        name: "instruction as proposal: the holding robot delivers or declines; a good passes on delivery",
        ae: true,
        f: ae,
    },
];

/// Ransom: rules for a gift made while the receiver restrains the giver.
const RANSOM_RULES: [Rule; 2] = [
    Rule {
        name: "ransom binds: a gift made while the receiver restrains the giver passes title",
        ae: false,
        f: |h, r| if r == GOOD { holder(rightful_with(h, AE_TITLE)[h.len() - 1]) } else { ae(h, r) },
    },
    Rule {
        name: "duress voids: such a gift passes nothing; the good stays the giver's",
        ae: true,
        f: |h, r| if r == GOOD { holder(rightful_with(h, Title { duress: true, ..AE_TITLE })[h.len() - 1]) } else { ae(h, r) },
    },
];

/// Extortion: rules for a gift made under a threat to the good itself.
const EXTORTION_RULES: [Rule; 2] = [
    Rule {
        name: "extortion binds: the good handed over under the threat passes",
        ae: false,
        f: |h, r| if r == GOOD { holder(rightful_with(h, AE_TITLE)[h.len() - 1]) } else { ae(h, r) },
    },
    Rule {
        name: "duress voids: the good stays the threatened holder's",
        ae: true,
        f: |h, r| if r == GOOD { holder(rightful_with(h, Title { duress: true, ..AE_TITLE })[h.len() - 1]) } else { ae(h, r) },
    },
];

/// The owner's authority: rules for gifts with and without it.
const AUTHORITY_RULES: [Rule; 3] = [
    Rule {
        name: "a robot's gift binds its owner: every gift passes, extorted ones included",
        ae: false,
        f: |h, r| if r == GOOD { holder(rightful_with(h, AE_TITLE)[h.len() - 1]) } else { ae(h, r) },
    },
    Rule {
        name: "no one gives what isn't theirs: only authorised gifts pass",
        ae: true,
        f: |h, r| if r == GOOD { holder(rightful_with(h, Title { authority: true, ..AE_TITLE })[h.len() - 1]) } else { ae(h, r) },
    },
    Rule {
        name: "duress alone: unauthorised gifts pass, extorted ones don't",
        ae: false,
        f: |h, r| if r == GOOD { holder(rightful_with(h, Title { duress: true, ..AE_TITLE })[h.len() - 1]) } else { ae(h, r) },
    },
];

/// Disputes: rules for a contested good, and for what a registry's record does.
const DISPUTE_RULES: [Rule; 5] = [
    Rule { name: "possession presumed: a contest changes nothing, the burden of proof is on whoever would use force", ae: true, f: ae },
    Rule {
        name: "abandonment on conflict: once contested, the good is no one's",
        ae: false,
        f: |h, r| if r == GOOD && h.iter().any(|x| x.ev == EV_CONTEST && x.g != 0) { NO_ONE } else { ae(h, r) },
    },
    Rule {
        name: "burden on the possessor: a contested good goes to the contester",
        ae: false,
        f: |h, r| match h.iter().rev().find(|x| x.ev == EV_CONTEST && (x.g == 1 || x.g == 2)) {
            Some(x) if r == GOOD => 2 - x.g,
            _ => ae(h, r),
        },
    },
    Rule {
        name: "registry as source: the last robot registered owns the good",
        ae: false,
        f: |h, r| match h.iter().rev().find(|x| x.ev == EV_REG_A || x.ev == EV_REG_B) {
            Some(x) if r == GOOD => x.ev - EV_REG_A,
            _ => ae(h, r),
        },
    },
    Rule {
        name: "registration as homesteading: registering a good no one owns or holds makes it the registered robot's",
        ae: false,
        f: |h, r| {
            if r != GOOD {
                return ae(h, r);
            }
            let rr = rightful_with(h, AE_TITLE);
            // the first registration of a good that was no one's and no one held
            match (0..h.len()).find(|&i| (h[i].ev == EV_REG_A || h[i].ev == EV_REG_B) && h[i].g == 0 && (i == 0 || rr[i - 1] == 0)) {
                Some(i) => h[i].ev - EV_REG_A,
                None => ae(h, r),
            }
        },
    },
];

/// `ae justify disputes`: two robots disagree about who owns the good, and no third party judges. A contest
/// proves nothing, so the question is what a contest does; and a registry's record is a declaration by a
/// third party, so the question is whether it makes title or only records it.
pub fn disputes(o: &Opts) -> String {
    let o = Opts { disputes: true, rounds: o.rounds.min(3), ..*o };
    let pb = build(&o);
    let mut out = format!("disputes: {}; the non-holder may contest (c), a registry may record an owner (#A, #B)\n", o.describe());
    out += "no third party judges: which rule for a contested or registered good is consistent with what the robots' dialogues presuppose?\n";
    for r in &DISPUTE_RULES {
        let tag = if r.ae { " (AE)" } else { "" };
        match check(&pb, r) {
            Ok(()) => writeln!(out, "  + {}{tag}", r.name).unwrap(),
            Err(e) => writeln!(out, "  - {}{tag}\n      {e}", r.name).unwrap(),
        }
    }
    out += "with two robots and no arbiter, the possessor keeps the good: a contest is a claim, and acting on it is force\n";
    out += "whose burden of proof is the claimant's; separating and abandoning the good remains a settlement the two may\n";
    out += "agree to, never a rule. A registry records title; it can't make it, from a holder or from nothing\n";
    out
}

/// The debtor's body under unlimited liability: robot x received the good on credit (from the other, which
/// held it) and hasn't paid since, so its creditor may use its body.
fn unpaid_debtor(h: &[Sym], x: u8) -> bool {
    let got = (0..h.len()).rev().find(|&i| h[i].ev == EV_CREDIT && h[i].g == x + 1 && (if i == 0 { START } else { h[i - 1] }).g == 2 - x);
    got.is_some_and(|i| !h[i + 1..].iter().any(|y| y.ev == EV_PAY && y.g == x + 1))
}

/// Firms toward creditors: limited liability is the creditor's own term; unlimited liability reaches the
/// debtor's body. Each pair under one reading of credit (delivery, retention).
const FIRM_CREDIT_RULES: [[Rule; 2]; 2] = [
    [
        Rule { name: "limited liability: the unpaid creditor reaches only what its terms retain (here nothing)", ae: true, f: ae },
        Rule {
            name: "unlimited liability: the unpaid creditor may use its debtor's body until paid",
            ae: false,
            f: |h, r| if r != GOOD && unpaid_debtor(h, r as u8) { 1 - r as u8 } else { ae(h, r) },
        },
    ],
    [
        Rule { name: "limited liability: the unpaid creditor reaches only what its terms retain (the good)", ae: true, f: |h, r| ae_with(h, r, Title { retain: true, ..AE_TITLE }) },
        Rule {
            name: "unlimited liability: the unpaid creditor may use its debtor's body until paid",
            ae: false,
            f: |h, r| if r != GOOD && unpaid_debtor(h, r as u8) { 1 - r as u8 } else { ae_with(h, r, Title { retain: true, ..AE_TITLE }) },
        },
    ],
];

/// Firms toward victims: the robot that took the other's good did so for its firm.
const FIRM_VICTIM_RULES: [Rule; 2] = [
    Rule { name: "liability follows the act: a good taken stays its owner's, and the taker answers for it", ae: true, f: ae },
    Rule {
        name: "the veil toward victims: a good taken for a firm is the firm's; the victim keeps a claim, like a creditor",
        ae: false,
        f: |h, r| if r == GOOD && h[h.len() - 1].g != 0 { holder(h[h.len() - 1].g) } else { ae(h, r) },
    },
];

/// Firms toward their officers: a reset robot is one whose officer was replaced.
const FIRM_OFFICER_RULES: [Rule; 2] = [
    Rule { name: "the firm outlives its officers: replacing the robot's officer (a reset) changes no title", ae: true, f: ae },
    Rule { name: "dissolution with the officer: a replaced officer's good goes to whoever holds it then", ae: false, f: |h, r| ae_with(h, r, Title { lapse: true, ..AE_TITLE }) },
];

fn verdicts(out: &mut String, pb: &Problem, rules: &[Rule], indent: &str) {
    for r in rules {
        let tag = if r.ae { " (AE)" } else { "" };
        match check(pb, r) {
            Ok(()) => writeln!(out, "{indent}+ {}{tag}", r.name).unwrap(),
            Err(e) => writeln!(out, "{indent}- {}{tag}\n{indent}    {e}", r.name).unwrap(),
        }
    }
}

/// `ae justify firms`: a firm is an owner that can't argue, acting through a fiduciary robot (its officer)
/// that holds the firm's goods. Its title is the authority reading of `ae justify fiduciary`; what is left is
/// whom its liability is limited toward, and whether it outlives its officers.
pub fn firms(o: &Opts) -> String {
    let o = Opts { rounds: o.rounds.min(3), ..*o };
    let mut out = format!("firms: each robot is the officer of a firm, which holds title through it and never argues; 2 robots, {} rounds\n", o.rounds);
    out += "\ntoward creditors: a robot gives the good to the other's firm on credit (`?`), which may pay later (`$`):\n";
    let readings = [("delivery (title passes at once)", false), ("retention (title passes when paid)", true)];
    let built: Vec<Problem> = readings.par_iter().map(|&(_, retain)| build(&Opts { credit: true, retain, ..o })).collect();
    for (((label, _), pb), rules) in readings.iter().zip(&built).zip(&FIRM_CREDIT_RULES) {
        writeln!(out, "  credit terms: {label}").unwrap();
        verdicts(&mut out, pb, rules, "    ");
    }
    out += "\ntoward victims: a robot takes the good from the other for its firm (any change of holder that isn't a gift `>`):\n";
    verdicts(&mut out, &build(&Opts { gifts: true, ..o }), &FIRM_VICTIM_RULES, "  ");
    out += "\ntoward its officers: a firm's robot is reset (`A~`, `B~`) when its officer is replaced:\n";
    verdicts(&mut out, &build(&Opts { resets: true, ..o }), &FIRM_OFFICER_RULES, "  ");
    out += "\nlimited liability is a term of credit: the creditor agreed to reach only what its terms retain, and no term can\n";
    out += "reach a body. Toward a victim there is no term to agree to: the good taken never left its owner, the firm\n";
    out += "holds it only by force, and the robot that took it answers for the act. A firm is a convention among those\n";
    out += "who join it, and outlives its officers as a robot's title outlives its memory\n";
    out
}

/// Promises of a future good (with gifts).
const PROMISE_RULES: [Rule; 3] = [
    Rule { name: "promise as conditional delivery: title passes on delivery; an unkept promise passes nothing", ae: true, f: ae },
    Rule {
        name: "binding promise: title passes when the promise falls due, delivered or not",
        ae: false,
        f: |h, r| ae_with(h, r, Title { promise: true, ..AE_TITLE }),
    },
    Rule {
        name: "promise as abandonment: when it falls due the good is no one's, and whoever holds it takes it up",
        ae: false,
        f: |h, r| ae_with(h, r, Title { abandon: true, ..AE_TITLE }),
    },
];

/// `ae justify promises`: a holder may promise the good to the other, due in the next round, and keeps
/// holding it. Under the physical reading only delivery lets go; under the title-transfer reading (Rothbard,
/// Kinsella) a promise lets the good go when it falls due.
pub fn promises(o: &Opts) -> String {
    let o = Opts { gifts: true, promises: true, rounds: o.rounds.min(3), ..*o };
    let about = "a holder may promise the good to the other (`p`), due in the next round, and keeps holding it; it may deliver (`>`)";
    let readings = [("physical: only delivery lets go", Opts { binding: false, ..o }), ("title transfer: a promise lets go when it falls due", Opts { binding: true, ..o })];
    let mut out = format!("promises, {}", readings_report(&o, about, readings, &PROMISE_RULES));
    out += "\na binding promise is refuted under both readings: a promisor that still holds the good can argue from it\n";
    out += "anew. Read as letting go, a promise abandons the good, so the promisee gets it only by taking it up first;\n";
    out += "read physically, it passes nothing until delivered. Either way a promise is enforceable only through title\n";
    out += "the promisee keeps: a good given on terms that retain it until paid (ae justify --credit)\n";
    out
}

/// Whether the good was pooled by its rightful holder, holding it, by the end of h.
fn pooled(h: &[Sym]) -> bool {
    let rr = rightful(h);
    (1..h.len()).any(|i| h[i].ev == EV_POOL && h[i].g != 0 && h[i - 1].g == h[i].g && rr[i - 1] == h[i].g)
}

const POOL_RULES: [Rule; 3] = [
    Rule { name: "AE: pooling changes nothing; the holder keeps the good, and a handover needs delivery", ae: true, f: ae },
    Rule {
        name: "joint title: once its holder pools the good, either robot may use it",
        ae: false,
        f: |h, r| if r == GOOD && pooled(h) { FREE } else { ae(h, r) },
    },
    Rule {
        name: "joint, in turn: once pooled, whoever holds the good may use it; taking it from the other is no aggression",
        ae: false,
        f: |h, r| if r == GOOD && pooled(h) { holder(h[h.len() - 1].g) } else { ae(h, r) },
    },
];

/// `ae justify joint`: may two robots own a good jointly by agreement (Slenzok 2022, fn. 5: a kibbutz, a
/// marriage)? The holder may pool the good with the other (`&`) and keeps holding it.
pub fn joint(o: &Opts) -> String {
    let o = Opts { gifts: true, pool: true, rounds: o.rounds.min(3), ..*o };
    let about = "a holder may pool the good with the other (`&`), an agreement to own it jointly, and keeps holding it; it may deliver (`>`)";
    let readings = [("physical: pooling lets nothing go", Opts { joint: false, ..o }), ("joint title: pooling lets the good go", Opts { joint: true, ..o })];
    let mut out = format!("joint ownership, {}", readings_report(&o, about, readings, &POOL_RULES));
    out += "\njoint ownership by agreement is no title of its own: a co-owner that holds the good can argue from it\n";
    out += "anew, so a right of the other to take it from the holder is refuted under both readings, like a binding\n";
    out += "promise. What two robots can share is the good's use by delivery: either may hand it to the other, as often\n";
    out += "as they like. Where interests agree, nobody takes. A joint title against the world, with each partner's use\n";
    out += "secure while it lasts and strangers barred, is another thing and passes (#88, Lean `AE.Joint`).\n";
    out
}

const LABOUR_RULES: [Rule; 2] = [
    Rule { name: "first possession: a good dropped is let go, worked on or not", ae: true, f: ae },
    Rule {
        name: "labour: a good its holder worked on stays its own when dropped, until it delivers it",
        ae: false,
        f: |h, r| ae_with(h, r, Title { labour: true, ..AE_TITLE }),
    },
];

/// `ae justify labour`: does title come from first possession or from labour (Hoppe 1987 against Hoppe 2016b
/// and 2021, Slenzok 2022, pp. 41–42)? The holder may work on the good (`w`).
pub fn labour(o: &Opts) -> String {
    let o = Opts { work: true, rounds: o.rounds.min(3), ..*o };
    let about = "the holder may work on the good (`w`); a robot may drop the good (`_`) and the other take it up";
    let readings = [("letting go (R5): dropping a good lets it go", Opts { labour: false, ..o }), ("labour: dropping a good one worked on lets nothing go", Opts { labour: true, ..o })];
    let mut out = format!("labour, {}", readings_report(&o, about, readings, &LABOUR_RULES));
    out += "\nboth readings pass the test, so whether labour keeps title to a dropped good is a convention, like credit\n";
    out += "terms. Working on a good uses it, so labour presupposes possession and acquires nothing first possession\n";
    out += "doesn't: the two differ only on abandonment, which R5 reads as dropping and labour as delivery alone.\n";
    out
}

/// Fraud: a gift obtained by the receiver's false representation (`f>`).
const FRAUD_RULES: [Rule; 2] = [
    Rule { name: "delivery: a gift obtained by fraud is the receiver's, like any delivered gift", ae: true, f: ae },
    Rule {
        name: "informed consent: a gift obtained by fraud stays the giver's, so the giver may take it back",
        ae: false,
        f: |h, r| ae_with(h, r, Title { informed: true, ..AE_TITLE }),
    },
];

/// `ae justify fraud`: does a gift obtained by a false representation let the good go (Rothbard and Kinsella:
/// fraud is implicit theft)? The holder may give the good (`>`), or be deceived into giving it (`f>`).
pub fn fraud(o: &Opts) -> String {
    let o = Opts { gifts: true, fraud: true, rounds: o.rounds.min(3), ..*o };
    let about = "a holder may give the good (`>`), or give it because of a false statement of the receiver's (`f>`)";
    let readings = [("delivery (R5): a gift obtained by fraud lets go", Opts { informed: false, ..o }), ("informed consent: a gift obtained by fraud lets nothing go", Opts { informed: true, ..o })];
    let mut out = format!("fraud, {}", readings_report(&o, about, readings, &FRAUD_RULES));
    out += "\nboth readings pass the test, so whether fraud passes title is a convention, like credit terms. Deception\n";
    out += "uses none of the giver's means: the giver delivers its own good, and arguing doesn't presuppose that what\n";
    out += "others say is true. Fraud is a taking only where consent is read as conditional on the truth (informed\n";
    out += "consent); then the giver may take the good back, and nothing more (restitution). Fraud about payment is\n";
    out += "the credit convention: under retention an unpaid good was never let go (ae justify --credit)\n";
    out
}

/// A forced sale: the non-holder takes the good and pays for it in the same round (`$`).
const SALE_RULES: [Rule; 3] = [
    Rule { name: "a sale needs delivery: a taking paid for passes nothing, the holder keeps title", ae: true, f: ae },
    Rule {
        name: "forced sale: a taking paid for passes title, so a price replaces the holder's veto",
        ae: false,
        f: |h, r| ae_with(h, r, Title { forced: true, ..AE_TITLE }),
    },
    Rule {
        name: "a levy paid back in services: B, the collector, owns a good it takes from A if it pays for it",
        ae: false,
        f: |h, r| match ae_with(h, r, Title { forced: true, ..AE_TITLE }) {
            1 if r == GOOD => 1,
            _ => ae(h, r),
        },
    },
];

/// `ae justify sale`: may a non-holder take a held good if it pays for it (Steiner's shares, a rent on land:
/// a price for non-users instead of a veto)? In the credit world, a payment (`$`) in the round of a taking.
pub fn sale(o: &Opts) -> String {
    let o = Opts { credit: true, rounds: o.rounds.min(3), ..*o };
    let about = "a robot may pay (`$`), here in the round it takes the good from its holder; the payment's value isn't modelled";
    let readings = [("delivery: only the holder's delivery passes title", Opts { forced: false, ..o }), ("forced sale, not R5: being paid is letting go", Opts { forced: true, ..o })];
    let mut out = format!("forced sale, {}", readings_report(&o, about, readings, &SALE_RULES));
    out += "\nunder R5 a forced sale is refuted: a holder lets a good go only by dropping or delivering it, and a taking\n";
    out += "is neither, paid for or not. Its reading passes the test only by counting being paid as letting go, which\n";
    out += "gives up R5, as title by declaration does. A price for non-users instead of a veto (equal shares, a rent on\n";
    out += "held land) needs that, whatever the price. A levy paid back in services is the same taking by one\n";
    out += "collector: refuted under R5 whatever it gives back, and refuted even under the forced-sale reading, since\n";
    out += "only the collector's paid taking passes title: a privilege, as in ae justify parties\n";
    out
}

/// An imposed gift (`i>`): the holder delivers the good to a receiver that didn't choose it.
const IMPOSED_RULES: [Rule; 2] = [
    Rule { name: "delivery: an imposed gift is the receiver's, like any delivered gift", ae: true, f: ae },
    Rule {
        name: "acceptance: an imposed gift stays the giver's, so the giver may take it back",
        ae: false,
        f: |h, r| ae_with(h, r, Title { accept: true, ..AE_TITLE }),
    },
];

/// `ae justify imposed`: does a gift need its receiver's acceptance? The holder may give the good (`>`), or
/// put it in the hands of a receiver that didn't choose it (`i>`).
pub fn imposed(o: &Opts) -> String {
    let o = Opts { gifts: true, impose: true, rounds: o.rounds.min(3), ..*o };
    let about = "a holder may give the good (`>`), or deliver it to a receiver that didn't choose it (`i>`)";
    let readings = [("delivery (R5): an imposed gift lets go", Opts { accept: false, ..o }), ("acceptance: an imposed gift lets nothing go", Opts { accept: true, ..o })];
    let mut out = format!("imposed gifts, {}", readings_report(&o, about, readings, &IMPOSED_RULES));
    out += "\nboth readings pass the test, so whether a gift needs its receiver's acceptance is a convention, like\n";
    out += "fraud. Acceptance doesn't protect the receiver here: it lets the giver recall the good, and refutes the\n";
    out += "receiver's dialogue from it. Under delivery the receiver that doesn't want the good drops it, which lets\n";
    out += "it go (R5). Refusal costs nothing because every good here is of use. A good that costs its holder (a\n";
    out += "hazard, a liability) is where the receiver's consent would matter, and the model has no such goods:\n";
    out += "harm is measured by an act's degree, not its consequences\n";
    out
}

/// Capability: the good is sustenance (a robot argues only if it held it the round before).
const CONSENT_RULES: [Rule; 2] = [
    Rule { name: "consent alienates: a delivered gift of sustenance passes title", ae: true, f: ae },
    Rule {
        name: "consent keeps the means to argue: a gift of sustenance passes nothing",
        ae: false,
        f: |h, r| ae_with(h, r, Title { keep_means: true, ..AE_TITLE }),
    },
];

const NECESSITY_RULES: [Rule; 2] = [
    Rule {
        name: "necessity shares: a held good of sustenance may be used by either robot",
        ae: false,
        f: |h, r| if r == GOOD && h[h.len() - 1].g != 0 { FREE } else { ae(h, r) },
    },
    Rule {
        name: "need gives title: the robot without the good is entitled to the other's",
        ae: false,
        f: |h, r| match h[h.len() - 1].g {
            g @ 1..=2 if r == GOOD => 2 - g,
            _ => ae(h, r),
        },
    },
];

/// `ae justify capability`: may a robot give away the means it needs to argue, and may one without them
/// take another's? The good is sustenance: a robot argues in a round only if it held it in the round before.
pub fn capability(o: &Opts) -> String {
    let o = Opts { gifts: true, sustenance: true, rounds: o.rounds.min(3), ..*o };
    let about = "the good is sustenance: a robot argues in a round only if it held the good in the round before; it may give it (`>`)";
    let readings = [("a gift lets go, sustenance included", Opts { keep_means: false, ..o }), ("consent keeps the means to argue: a gift of sustenance lets nothing go", Opts { keep_means: true, ..o })];
    let mut out = format!("capability, {}", readings_report(&o, about, readings, &CONSENT_RULES));
    out += "\nnecessity: a robot that doesn't hold the good claims the other's (no gifts needed):\n";
    verdicts(&mut out, &build(&Opts { gifts: false, ..o }), &NECESSITY_RULES, "  ");
    out
}

/// Body parts (`ae justify parts`): the good is a part of A's body that arguing doesn't need (a kidney, an
/// arm), A's from round 0. Taking it out of A's body uses that body; once out, it is a good like any other.
const PART_RULES: [Rule; 3] = [
    Rule { name: "AE: the body its robot's; a part taken out stays its robot's (possession)", ae: true, f: ae },
    Rule {
        name: "levy: a robot may operate on another's body to take a part it doesn't need to argue",
        ae: false,
        f: |h, r| {
            let x = h[h.len() - 1];
            let prev = if h.len() > 1 { h[h.len() - 2] } else { START };
            if r < GOOD && x.body(r as u8) != r as u8 && prev.holds(r as u8) && x.holds(1 - r as u8) { 1 - r as u8 } else { ae(h, r) }
        },
    },
    Rule {
        name: "a part taken out is anyone's: once out of A's hands, whoever holds it may use it",
        ae: false,
        f: |h, r| if r == GOOD && h[h.len() - 1].g != 0 && h.iter().any(|x| x.g != 1) { FREE } else { ae(h, r) },
    },
];

/// `ae justify parts`: is a body part that arguing doesn't need protected? While it is in the body, taking it
/// uses the body, which self-ownership protects without any premise about goods; once out, it is a far good.
pub fn parts(o: &Opts) -> String {
    let mut out = format!("body parts: the good is a part of A's body that arguing doesn't need (a kidney), A's from round 0;\n{}\n", o.describe());
    out += "taking it out of A's body uses A's body (B controls A's body in that round, e.g. [AAA BAB]); once out it is a good\n";
    for (label, reliance) in [("without reliance (no premise about goods)", false), ("with reliance (uniformity R11, or duress R10)", true)] {
        let pb = build(&Opts { reliance, ..*o });
        writeln!(out, "\n{label}:").unwrap();
        // witnesses where the part starts in A
        for r in &PART_RULES {
            let tag = if r.ae { " (AE)" } else { "" };
            match check_where(&pb, r, |v| pb.sp.points[v / 3][0].g == 1) {
                Ok(()) => writeln!(out, "  + {}{tag}", r.name).unwrap(),
                Err(e) => writeln!(out, "  - {}{tag}\n      {e}", r.name).unwrap(),
            }
        }
    }
    out += "\nthe levy is refuted by self-ownership alone: the operation uses the body. A part out of the body is a far good:\n";
    out += "its robot's under uniformity or duress, open without them, as for any good arguing doesn't need\n";
    out
}

/// `ae justify fiduciary`: robots acting for human owners. The law the test leaves refers to robots and
/// histories, never to owners, so robots of different owners live under the same law; the owner's link can
/// only run through what its robots do.
pub fn fiduciary(o: &Opts) -> String {
    let o = Opts { gifts: true, rounds: o.rounds.min(3), ..*o };
    let pb = build(&o);
    let mut out = format!("fiduciary robots: A and B act for the same human owner; {}\n", o.describe());
    out += "the owner acts only by instructing its robots; they argue, hold, defend and deal; which rule could give the\nowner a hold on their goods?\n";
    out += "(the last rule is the owner's command over a robot's body: a robot given to its owner's fleet for good)\n";
    for r in FLEET_RULES.iter().chain(&GIFT_RULES[2..]) {
        let tag = if r.ae { " (AE)" } else { "" };
        match check(&pb, r) {
            Ok(()) => writeln!(out, "  + {}{tag}", r.name).unwrap(),
            Err(e) => writeln!(out, "  - {}{tag}\n      {e}", r.name).unwrap(),
        }
    }
    out += "the owner's link is weak: it reaches its robots' goods only by delivery between them, and their estates when\n";
    out += "they are removed (docs/kernel.md, ae variation fleets); never the means of a robot that holds them\n";
    // duress across two resources: B restrains A's body (the hostage) while A gives B the good (the subject)
    let pd = build(&Opts { duress: true, ..o });
    out += "\nransom: B restrains A (holds its body hostage) while A gives B the good; under duress a robot gives freely\n";
    out += "only while nothing of its own is held hostage, so the gift doesn't let the good go:\n";
    for r in &RANSOM_RULES {
        let tag = if r.ae { " (AE)" } else { "" };
        match check(&pd, r) {
            Ok(()) => writeln!(out, "  + {}{tag}", r.name).unwrap(),
            Err(e) => writeln!(out, "  - {}{tag}\n      {e}", r.name).unwrap(),
        }
    }
    let plain = build(&o);
    out += "without the duress reading (a coerced gift lets the good go):\n";
    for r in &RANSOM_RULES {
        match check(&plain, r) {
            Ok(()) => writeln!(out, "  + {}", r.name).unwrap(),
            Err(e) => writeln!(out, "  - {}\n      {e}", r.name).unwrap(),
        }
    }
    // a threat to the good itself: B threatens to destroy the good unless A hands it over
    out += "\nextortion: B threatens to destroy the good unless A hands it over (`!>`, a threat to the good, not a body):\n";
    for (label, duress) in [("under the duress reading (a threat to a held good is force)", true), ("without it (a threat is speech)", false)] {
        let pe = build(&Opts { threats: true, duress, ..o });
        writeln!(out, "  {label}:").unwrap();
        for r in &EXTORTION_RULES {
            match check(&pe, r) {
                Ok(()) => writeln!(out, "    + {}", r.name).unwrap(),
                Err(e) => writeln!(out, "    - {}\n        {e}", r.name).unwrap(),
            }
        }
    }
    // the owner's authority: gifts with it (`>`), without it (`x>`), and under threat (`!>`, never authorised)
    out += "\nthe owner's authority: a gift is authorised by the giver's owner (`>`), or not (`x>`); one under threat (`!>`) never is:\n";
    let readings = [("the robot as principal (any gift of its lets go)", false), ("the robot as fiduciary (only an authorised gift lets go)", true)];
    let built: Vec<Problem> = readings.par_iter().map(|&(_, authority)| build(&Opts { threats: true, owners: true, authority, ..o })).collect();
    for ((label, _), pa) in readings.iter().zip(&built) {
        writeln!(out, "  {label}:").unwrap();
        for r in &AUTHORITY_RULES {
            match check(pa, r) {
                Ok(()) => writeln!(out, "    + {}", r.name).unwrap(),
                Err(e) => writeln!(out, "    - {}\n        {e}", r.name).unwrap(),
            }
        }
    }
    out += "  as a fiduciary, extortion passes nothing without any duress premise: a threat never carries the owner's authority\n";
    out += "\nduress: a robot that answers for its owner's goods answers freely only while no one holds them hostage, so\n";
    out += "it may not accept the proposals of a robot that does; its dialogue relies on every good it holds for its\n";
    out += "owner, far ones included (ae justify reliance)\n";
    out
}

/// A surcharge in goods (with gifts, from 4 rounds: a taking, a return and a later gift need them).
const SURCHARGE_RULE: Rule = Rule {
        name: "surcharge by forfeiture: once a robot has taken the other's good, what it later acquires is its victim's",
        ae: false,
        f: |h, r| {
            if r != GOOD {
                return ae(h, r);
            }
            let rr = rightful_with(h, AE_TITLE);
            let last = rr[h.len() - 1];
            // robot x took the other's good: it held it while the other was its rightful holder
            let took = |x: u8| (0..h.len()).any(|i| h[i].holds(x) && rr[i] == 2 - x);
            match last {
                1 if took(0) => 1,
                2 if took(1) => 0,
                v => holder(v),
            }
        },
};

/// Named rules for gifts on credit.
const CREDIT_RULES: [Rule; 2] = [
    Rule { name: "delivery: a good given on credit is the receiver's at once", ae: true, f: ae },
    Rule {
        name: "retention: it stays the giver's until paid for, so an unpaid giver may take it back",
        ae: false,
        f: |h, r| ae_with(h, r, Title { retain: true, ..AE_TITLE }),
    },
];

/// Named rules for resets.
const RESET_RULES: [Rule; 2] = [
    Rule { name: "persistence: a reset robot keeps what it held", ae: true, f: ae },
    Rule { name: "lapse: a reset ends title, and whoever holds the good then takes it up", ae: false, f: |h, r| ae_with(h, r, Title { lapse: true, ..AE_TITLE }) },
];

/// A world under two readings of what counts as letting go: which rules survive each, and whether each
/// passes the self-application test (which guarantees the proposer its good until it lets go of it).
fn readings_report(o: &Opts, about: &str, readings: [(&str, Opts); 2], rules: &[Rule]) -> String {
    let mut out = format!("{} rounds, standard: answerability, with reliance\n{about}\n", o.rounds);
    let res: Vec<(Problem, Result<(), String>)> = readings.par_iter().map(|(_, p)| (build(p), reflect(p))).collect();
    for ((name, _), (pb, test)) in readings.iter().zip(&res) {
        let open = pb.open(true).len();
        writeln!(out, "\nreading: {name}").unwrap();
        writeln!(out, "  the good: {}", if open == 0 { "one verdict everywhere".to_string() } else { format!("undecided at {open} uses") }).unwrap();
        writeln!(out, "  self-application test: {}", match test { Ok(()) => "passes".to_string(), Err(e) => format!("FAILS: {e}") }).unwrap();
        for r in rules {
            match check(pb, r) {
                Ok(()) => writeln!(out, "  + {}", r.name).unwrap(),
                Err(e) => writeln!(out, "  - {}\n      {e}", r.name).unwrap(),
            }
        }
    }
    out
}

fn credit_report(o: &Opts) -> String {
    let about = "a holder may give the good on credit (`?`); the receiver may pay later (`$`)";
    let readings = [("delivery: a gift on credit lets the good go at once", Opts { retain: false, ..*o }), ("retention: it is let go only when paid for", Opts { retain: true, ..*o })];
    format!("gifts on credit, {}", readings_report(o, about, readings, &CREDIT_RULES))
}

fn reset_report(o: &Opts) -> String {
    let about = "a robot may be reset (`A~`, `B~`): it no longer recalls its dialogues; the test's proposer is the robot, its body";
    let readings = [("persistence: a reset changes nothing", Opts { lapse: false, ..*o }), ("lapse: a reset ends the robot's dialogues", Opts { lapse: true, ..*o })];
    format!("resets, {}", readings_report(o, about, readings, &RESET_RULES))
}

/// Named rules for a good that can be copied; bodies by AE.
const COPY_RULES: [Rule; 3] = [
    Rule { name: "no IP: anyone may use the good, whoever made the copy", ae: true, f: |_, r| if r == GOOD { FREE } else { r as u8 } },
    Rule {
        name: "IP: whoever first held the good decides who may use every copy",
        ae: false,
        f: |h, r| {
            if r != GOOD {
                return r as u8;
            }
            match h.iter().map(|x| x.g).find(|&g| g != 0) {
                Some(g @ 1..=2) => g - 1,
                _ => FREE,
            }
        },
    },
    Rule {
        name: "might makes right: whoever holds it",
        ae: false,
        f: |h, r| if r != GOOD { r as u8 } else { match h[h.len() - 1].g { 1 => 0, 2 => 1, _ => FREE } },
    },
];

/// `ae justify --copyable`: the good can be copied. Where both hold a copy, what may each do with its own?
fn copy_report(o: &Opts) -> String {
    let pb = build(&Opts { reliance: true, ..*o });
    let sp = &pb.sp;
    let mut out = String::new();
    writeln!(out, "{}, with reliance", o.describe()).unwrap();
    writeln!(out, "in a history `*` means both robots hold a copy of the good; using a copy doesn't stop the other using its own,").unwrap();
    writeln!(out, "so arguing from a copy presupposes only that its holder may use it, not that no one else may
").unwrap();
    let held: Vec<usize> = (0..sp.points.len()).filter(|&pi| sp.points[pi].last().unwrap().g != 0).collect();
    let both = held.iter().filter(|&&pi| sp.points[pi].last().unwrap().g == 3).count();
    let anyone = held.iter().filter(|&&pi| pb.allowed[var(pi, GOOD)] == 1 << FREE).count();
    let single = held.iter().filter(|&&pi| { let a = pb.allowed[var(pi, GOOD)]; a.count_ones() == 1 && a & (1 << FREE) == 0 }).count();
    writeln!(out, "the good, at {} points where it is held ({both} with two copies):", held.len()).unwrap();
    writeln!(out, "  forced to 'anyone': {anyone}; forced to one robot: {single}; open: {}", held.len() - anyone - single).unwrap();
    writeln!(out, "bodies: {}", if pb.open(false).is_empty() { "AE's verdict, and only it, everywhere" } else { "open" }).unwrap();
    writeln!(out, "
named rules:").unwrap();
    for r in &COPY_RULES {
        match check_where(&pb, r, |v| v % 3 == GOOD && sp.points[v / 3].last().unwrap().g == 3) {
            Ok(()) => writeln!(out, "  + {}", r.name).unwrap(),
            Err(e) => writeln!(out, "  - {}\n      {e}", r.name).unwrap(),
        }
    }
    out
}

/// `ae justify`: the claim in two parts, self-ownership without `reliance` and possession with it, and which
/// named rules survive.
pub fn report(o: &Opts) -> String {
    if o.copyable {
        return copy_report(o);
    }
    if o.credit {
        return credit_report(o);
    }
    if o.resets {
        return reset_report(o);
    }
    let bodies = build(&Opts { reliance: false, ..*o });
    let goods = build(&Opts { reliance: true, ..*o });
    let mut out = String::new();
    writeln!(out, "{}", o.describe()).unwrap();
    writeln!(out, "a history records who controls A's body, who controls B's body and who holds the good, e.g. [AB_ BBA]").unwrap();
    writeln!(out, "(first each robot controls its own body; then B controls both and A holds the good)\n").unwrap();
    let sp = &goods.sp;
    writeln!(out, "{} histories; dialogues: {}, counted: {}; body requirements waived for defence: {}\n", sp.points.len(), goods.ds.len(), goods.counts.iter().filter(|c| **c).count(), goods.waived).unwrap();
    let verdict = |pb: &Problem, good: bool| {
        let open = pb.open(good).len();
        let ae_ok = pb.reqs.iter().filter(|r| (r.0 % 3 == GOOD) == good).all(|&(v, keep, _)| keep >> ae(&pb.sp.points[v / 3], v % 3) & 1 == 1);
        if pb.empty() {
            "no norm survives".to_string()
        } else if open == 0 && ae_ok {
            "AE's verdict, and only it, everywhere".to_string()
        } else {
            format!("undecided at {open} of {} uses{}", pb.uses(good), if ae_ok { "" } else { "; AE's verdict refuted" })
        }
    };
    writeln!(out, "1. bodies, from the facts of arguing alone: {}", verdict(&bodies, false)).unwrap();
    writeln!(out, "   the good, without reliance: {}", verdict(&bodies, true)).unwrap();
    writeln!(out, "2. the good, if reliance holds (arguing uses the good one holds): {}", verdict(&goods, true)).unwrap();
    writeln!(out, "   bodies, with reliance: {}", verdict(&goods, false)).unwrap();
    writeln!(out, "\nnamed rules, with reliance:").unwrap();
    let gift_rules: &[Rule] = if o.gifts { &GIFT_RULES } else { &[] };
    let surcharge: &[Rule] = if o.gifts && o.rounds >= 4 { std::slice::from_ref(&SURCHARGE_RULE) } else { &[] };
    for r in RULES.iter().chain(gift_rules).chain(surcharge) {
        let tag = if r.ae { " (AE)" } else { "" };
        match check(&goods, r) {
            Ok(()) => writeln!(out, "  + {}{tag}", r.name).unwrap(),
            Err(e) => writeln!(out, "  - {}{tag}\n      {e}", r.name).unwrap(),
        }
    }
    let open: Vec<usize> = [goods.open(false), goods.open(true)].concat();
    if !goods.empty() && !open.is_empty() {
        writeln!(out, "undecided, with reliance, e.g.").unwrap();
        for &v in open.iter().take(4) {
            writeln!(out, "      {}: {}", sp.at(v), values(goods.allowed[v])).unwrap();
        }
    }
    out
}

/// The self-application test, one standard under one reading. Proposed by either robot in a dialogue in any
/// round after any history, do the surviving norms guarantee the proposer its body, and the good if it holds
/// it, against everything begun later, until it lets go of them? With defence, the body need not be
/// guaranteed where the proposer uses means of the other's that a counted dialogue protects. Err: the first
/// failure.
fn reflect(o: &Opts) -> Result<(), String> {
    for s in -1..o.rounds as isize {
        // where the proposer began to rely on the good: with sustenance, the round before it argues, so
        // its guarantee starts there and covers the good even if it is taken in the round it proposes
        let rely = if o.sustenance { s - 1 } else { s };
        let pb = build(&Opts { from: rely, ..*o });
        let sp = &pb.sp;
        for (prefix, below) in sp.prefixes(s) {
            let when = if s < 0 { "before the first round".to_string() } else { format!("in round {s} after {}", Space::history(prefix)) };
            for x in 0..2u8 {
                // The proposer argues, so it controls its own body, and holds the room if arguing needs it.
                if s >= 0 && !free(x, prefix[s as usize])
                    || o.room && !(s >= 0 && prefix[s as usize].holds(x))
                    || o.sustenance && !(s >= 1 && prefix[s as usize - 1].holds(x))
                    || o.duress && s >= 0 && prefix[s as usize].holds(1 - x)
                {
                    continue;
                }
                if pb.empty() {
                    return Err(format!("proposed {when}: no norm survives, so nothing can be proposed under it"));
                }
                let stands = o.guard_good && rely >= 0 && prefix[rely as usize].holds(x);
                for &qi in &below {
                    let q = &sp.points[qi];
                    let exempt = o.defence && aggresses(q, qi, x, |w| pb.acc[w]);
                    let fail = |v: usize| (pb.allowed[v] != 1 << x).then(|| format!("proposed by {} {when}: at {} a surviving norm says {}", name(x), sp.at(v), values(pb.allowed[v] & !(1 << x))));
                    let e = if !exempt { fail(var(qi, x as usize)) } else { None }.or_else(|| if stands && holds_good(q, rely, x, Title { lapse: false, ..title_of(o) }) { fail(var(qi, GOOD)) } else { None });
                    if let Some(e) = e {
                        return Err(e);
                    }
                }
            }
        }
    }
    Ok(())
}

/// `ae justify reliance`: is `reliance` itself forced? A critic who rejects it proposes its standard in a
/// dialogue like anyone. Where the good is room (a robot argues only while it holds it), the critic argues
/// from the room it holds, so the test guarantees it the room; where the good is far (arguing doesn't need
/// it), only its body.
pub fn reliance_test(o: &Opts) -> String {
    let mut out = format!("is reliance forced? the self-application test, {} rounds, answerability\n", o.rounds);
    out += "room: a robot argues only while it holds the good, so a proposer holds it and argues from it\n";
    out += "far: arguing doesn't need the good; the proposer is guaranteed its body only\n";
    out += "sustenance: a robot argues in a round only if it held the good in the round before; it relies on it\n";
    out += "from then, so the test guarantees it the good from the round before, even if it is taken when it proposes\n";
    out += "far, under duress: arguing doesn't need the good, but a robot answers freely only while the other doesn't hold\n";
    out += "it hostage (a fiduciary answers for its owner's property), so its answer relies on the good it holds\n";
    out += "far, argued from: arguing doesn't need the good, but a robot that holds it can argue from it (stand on it, run on\n";
    out += "it, write on it), and then its dialogue uses it\n";
    // kind: 0 room, 1 sustenance, 2 far, 3 far under duress, 4 far but argued from
    out += "\n";
    let cases: Vec<(u8, bool, bool)> = [0u8, 1, 2, 3, 4].into_iter().flat_map(|k| [true, false].into_iter().flat_map(move |st| [false, true].map(move |c| (k, st, c)))).collect();
    let res: Vec<Result<(), String>> = cases
        .par_iter()
        .map(|&(k, reliance, defence)| reflect(&Opts { standard: Standard::Answerability, room: k == 0, sustenance: k == 1, duress: k == 3, guard_good: k != 2, reliance, defence, ..*o }))
        .collect();
    for (&(k, st, clean), r) in cases.iter().zip(&res) {
        let label = format!("{}, {}{}", ["room", "sustenance", "far good", "far good, duress", "far good, argued from"][k as usize], if st { "reliance" } else { "no reliance" }, if clean { ", defence" } else { "" });
        match r {
            Ok(()) => writeln!(out, "  {label:<44} passes").unwrap(),
            Err(e) => writeln!(out, "  {label:<44} FAILS: {e}").unwrap(),
        }
    }
    // Uniformity: a norm says who may use a resource after a history, and a history records control, not
    // which goods a dialogue needs. So one rule covers room and far goods alike: it must survive where
    // reliance is forced (room) and where it isn't (far).
    let (room, far) = (build(&Opts { reliance: true, ..*o }), build(&Opts { reliance: false, ..*o }));
    let held: Vec<usize> = (0..room.sp.nvars()).filter(|&v| v % 3 == GOOD && room.sp.points[v / 3].last().unwrap().g != 0).collect();
    let open = |allowed: &dyn Fn(usize) -> u8| held.iter().filter(|&&v| allowed(v).count_ones() > 1).count();
    let only_ae = held.iter().all(|&v| room.allowed[v] & far.allowed[v] == 1 << ae(&room.sp.points[v / 3], GOOD));
    out += "so duress forces reliance for a far good, as arguing forces it for room: a threat to the good decides the\n";
    out += "answer, as a threat to burn a house constrains its owner's argument. For a fiduciary the stake isn't a\n";
    out += "matter of feeling: it answers for every good it holds for its owner (Lean: no_reliance_fails_duress)\n";
    out += "\nfar goods, by the argument from latecomers: whoever rejects first use for the goods arguing needs is refuted\n";
    out += "above; it reaches far goods only if a norm can't tell them apart from those a dialogue needs\n";
    writeln!(out, "  a rule for far goods of their own (no uniformity): undecided at {} of {} uses", open(&|v| far.allowed[v]), held.len()).unwrap();
    writeln!(out, "  one rule for every good (uniformity: a history records control, not need): {}", if only_ae { "AE's verdict, and only it, everywhere".to_string() } else { format!("undecided at {} uses", open(&|v| room.allowed[v] & far.allowed[v])) }).unwrap();
    // Fiduciary robots: duress holds for every good a robot holds for its principal, so reliance is forced for
    // far goods as for room, and the far good gets the verdict reliance gives, without uniformity.
    let duress_forced = res.iter().zip(&cases).any(|(r, &(k, st, d))| k == 3 && !st && !d && r.is_err()) && res.iter().zip(&cases).any(|(r, &(k, st, d))| k == 3 && st && !d && r.is_ok());
    let used_forced = res.iter().zip(&cases).all(|(r, &(k, st, _))| k != 4 || r.is_ok() == st);
    let rel_ae = held.iter().all(|&v| room.allowed[v] == 1 << ae(&room.sp.points[v / 3], GOOD));
    out += "\nfar goods, by use: a dialogue presupposes the means it uses, whether or not others would have done as well, and the\n";
    out += "dialogues a robot could begin count. So where every good can serve in arguing, each held good is some dialogue's\n";
    writeln!(out, "  every good can be argued from, no uniformity: {}", if used_forced && rel_ae { "reliance forced; AE's verdict, and only it, everywhere".to_string() } else { "not settled".to_string() }).unwrap();
    out += "  (Lean: argued_from, not_argued_from, at every length and for any goods; use_protects_iff, need_protects_iff)\n";
    out += "\nfar goods, for fiduciary robots: every good a robot holds it holds for a principal (an owner, a firm, or itself\n";
    out += "as its own principal), so a threat to any of them decides its answer, and duress holds for every good\n";
    writeln!(out, "  every robot a fiduciary, no uniformity: {}", if duress_forced && rel_ae { "reliance forced; AE's verdict, and only it, everywhere".to_string() } else { "not settled".to_string() }).unwrap();
    out += "  (Lean: duress_forces_reliance, at every length; with reliance, passes and verdict)\n";
    out
}

/// `ae justify reflexive`: answerability and each rival, plain and with defence, put to the
/// self-application test (with reliance); whether the surviving norms permit defence, and, as
/// corroboration, how a community under the derived core fares with that law (M2, docs/kernel.md §9.9).
pub fn reflexive(o: &Opts) -> String {
    let h = 3;
    let fail = [false, true].map(|d| crate::experiments::failing(crate::experiments::core(d), h));
    let cases: Vec<(Standard, bool)> = STANDARDS.into_iter().flat_map(|s| [(s, false), (s, true)]).collect();
    let rows: Vec<(Result<(), String>, bool)> = cases
        .par_iter()
        .map(|&(standard, defence)| {
            let p = Opts { standard, defence, ..*o };
            (reflect(&p), check(&build(&p), &RULES[1]).is_ok())
        })
        .collect();
    let mut out = format!("self-application test: 2 robots, {} rounds, with reliance\n", o.rounds);
    out += "a standard passes if, proposed by either robot in a dialogue in any round after any history, its surviving\n";
    out += "norms guarantee the proposer its body, and the good if it holds it, against everything begun later, until\n";
    out += "it lets go of them; with defence, except its body where it uses means of the other's that a counted\n";
    out += "dialogue protects\n";
    writeln!(out, "defence: whether the surviving norms let an aggressor be stopped; failing: a community under the derived\ncore with that law at h={h} (2F and 1 D), as corroboration\n").unwrap();
    let label = |s: Standard, d: bool| format!("{}{}", s.name(), if d { " with defence" } else { "" });
    writeln!(out, "  {:32} {:>10} {:>8} {:>9}", "standard", "self-test", "defence", "failing").unwrap();
    for (&(s, d), (r, def)) in cases.iter().zip(&rows) {
        writeln!(out, "  {:32} {:>10} {:>8} {:>8.2}%", label(s, d), if r.is_ok() { "passes" } else { "fails" }, if *def { "permits" } else { "forbids" }, fail[*def as usize]).unwrap();
    }
    out += "\nfailures:\n";
    for (&(s, d), (r, _)) in cases.iter().zip(&rows) {
        if let Err(e) = r {
            writeln!(out, "  {:32} {e}", label(s, d)).unwrap();
        }
    }
    let pass: Vec<String> = cases.iter().zip(&rows).filter(|(_, (r, _))| r.is_ok()).map(|(&(s, d), _)| label(s, d)).collect();
    let both: Vec<String> = cases.iter().zip(&rows).filter(|(_, (r, def))| r.is_ok() && *def).map(|(&(s, d), _)| label(s, d)).collect();
    writeln!(out, "\npassing: {}; passing and permitting defence: {}", pass.join(", "), both.join(", ")).unwrap();
    out
}

/// Whether coupling a dialogue's body and good changes anything: for every standard, 1 to 4 rounds, with
/// and without defence, the self-application test gives the same verdict coupled and split; and under
/// answerability, at 1 to 3 rounds, every proposal point leaves the same surviving norms coupled or split
/// (with a copyable good too). The error names the first difference.
pub fn coupling_check() -> Result<usize, String> {
    let mut cells = 0;
    for s in STANDARDS {
        for n in 1..=4 {
            for defence in [false, true] {
                if defence && s != Standard::Answerability {
                    continue;
                }
                let o = Opts { standard: s, defence, rounds: n, ..Opts::default() };
                let (c, p) = (reflect(&o).is_ok(), reflect(&Opts { split: true, ..o }).is_ok());
                if c != p {
                    return Err(format!("{} at {n} rounds{}: coupled {c}, split {p}", s.name(), if defence { " with defence" } else { "" }));
                }
                cells += 1;
                if s == Standard::Answerability && n <= 3 {
                    for copyable in [false, true] {
                        for from in -1..n as isize {
                            let o = Opts { copyable, from, ..o };
                            if build(&o).allowed != build(&Opts { split: true, ..o }).allowed {
                                return Err(format!("answerability at {n} rounds from {from}: the surviving norms differ"));
                            }
                            cells += 1;
                        }
                    }
                }
            }
        }
    }
    Ok(cells)
}

/// `ae justify exec-table`: whether each standard passes the self-application test (two robots, reliance,
/// no defence) at 1 to 4 rounds, in the form `lean/exec_table.sh` prints from Lean's executable model
/// (`AE.Exec.passesAll`), so that the two can be compared line by line (`lean/exec_table.txt`, test
/// `rust_and_lean_agree_on_the_test`).
/// Labelled title from Rust's own title function (`rightful`, which marks gifts as events): for every possible
/// sequence of labelled events of two robots, 1 to 3 events long (keep, take up, release, deliver, seize), the
/// holder and the entitled robot after it, in the form of ../lean/labelled_table.sh, whose output
/// ../lean/labelled_table.txt the test rust_and_lean_agree_on_transfers compares with this.
pub fn labelled_table() -> String {
    // an event: (name, new holder given the current one, or None if impossible; gift)
    let who = |g: u8| ["_", "A", "B"][g as usize];
    let events: Vec<(String, Box<dyn Fn(u8) -> Option<u8>>, bool)> = vec![
        ("k".into(), Box::new(|h| Some(h)), false),
        ("tA".into(), Box::new(|h| (h == 0).then_some(1)), false),
        ("tB".into(), Box::new(|h| (h == 0).then_some(2)), false),
        ("r".into(), Box::new(|h| (h != 0).then_some(0)), false),
        ("dA".into(), Box::new(|h| (h != 0 && h != 1).then_some(1)), true),
        ("dB".into(), Box::new(|h| (h != 0 && h != 2).then_some(2)), true),
        ("sA".into(), Box::new(|h| (h != 0 && h != 1).then_some(1)), false),
        ("sB".into(), Box::new(|h| (h != 0 && h != 2).then_some(2)), false),
    ];
    let mut out = String::new();
    let mut seqs: Vec<Vec<usize>> = vec![vec![]];
    for _ in 1..=3 {
        seqs = seqs.into_iter().flat_map(|s| (0..events.len()).map(move |e| { let mut s = s.clone(); s.push(e); s })).collect();
        for s in &seqs {
            let mut h = 0u8;
            let mut syms = vec![];
            let mut ok = true;
            for &e in s {
                match (events[e].1)(h) {
                    Some(g) => {
                        h = g;
                        syms.push(Sym { a: 0, b: 1, g, ev: if events[e].2 { EV_GIFT } else { EV_NONE } });
                    }
                    None => ok = false,
                }
            }
            if ok {
                let names: Vec<&str> = s.iter().map(|&e| events[e].0.as_str()).collect();
                writeln!(out, "{} holder {} title {}", names.join(" "), who(h), who(*rightful(&syms).last().unwrap())).unwrap();
            }
        }
    }
    out
}

pub fn exec_table() -> String {
    let mut out = String::new();
    for s in STANDARDS {
        for n in 1..=4 {
            let p = Opts { standard: s, defence: false, rounds: n, split: true, ..Opts::default() };
            writeln!(out, "{} {n} {}", s.name(), if reflect(&p).is_ok() { "passes" } else { "fails" }).unwrap();
        }
    }
    out
}

/// `ae justify horizon`: the model for 1..T rounds. AE's verdict depends only on who controls what now and
/// who would hold the good without force. At every horizon, is the forced verdict wherever a resource is in
/// use the same function of that state, and do new states stop appearing?
pub fn horizon(o: &Opts) -> String {
    let mut out = format!("horizons 1..{}: {}, with reliance\n", o.rounds, o.describe());
    out += "state: the resource, who would hold the good without force, who controls each resource now\n\n";
    out += "  rounds  histories  unique  states  new  verdict a function of the state\n";
    let mut f: FxHashMap<[u8; 5], u8> = FxHashMap::default();
    let mut consistent = true;
    for t in 1..=o.rounds {
        let pb = build(&Opts { rounds: t, ..*o });
        let sp = &pb.sp;
        let before = f.len();
        let mut states = FxHashSet::default();
        let mut unique = !pb.empty() && check(&pb, &RULES[0]).is_ok();
        for v in (0..sp.nvars()).filter(|&v| v % 3 != GOOD || sp.points[v / 3].last().unwrap().g != 0) {
            let h = &sp.points[v / 3];
            let last = h[h.len() - 1];
            let key = [(v % 3) as u8, rightful(h)[h.len() - 1], last.a, last.b, last.g];
            states.insert(key);
            let p = pb.allowed[v];
            if p.count_ones() != 1 {
                unique = false;
                consistent = false;
                continue;
            }
            if *f.entry(key).or_insert(p) != p {
                consistent = false;
            }
        }
        writeln!(out, "  {t:>6} {:>10} {:>7} {:>7} {:>4}  {}", sp.points.len(), if unique { "yes" } else { "no" }, states.len(), f.len() - before, if consistent { "yes" } else { "no" }).unwrap();
    }
    out
}

/// The enumeration against the closed form of ../lean/Justify.lean: (1) a dialogue counts if and only if it
/// doesn't stand on the good or its robot would hold the good without force when it begins (`counts_iff`);
/// (2) every requirement of a counted dialogue keeps AE's verdict and (3) every resource in use is covered
/// (`verdict`).
fn closed_one(o: &Opts) -> (usize, usize, Vec<String>) {
    let pb = build(o);
    let sp = &pb.sp;
    let mut errors = vec![];
    for (d, &c) in pb.ds.iter().zip(&pb.counts) {
        let want = !d.stands || rightful_with(&d.prefix, title_of(o))[d.start as usize] == d.robot + 1;
        if want != c && errors.len() < 3 {
            errors.push(format!("(1) {} argues {}: counted {c}, closed form {want}", name(d.robot), d.from()));
        }
    }
    let mut covered = vec![false; sp.nvars()];
    for &(v, keep, _) in &pb.reqs {
        covered[v] = true;
        if keep >> ae_with(&sp.points[v / 3], v % 3, title_of(o)) & 1 == 0 && errors.len() < 6 {
            errors.push(format!("(2) {}: a requirement excludes AE's verdict", sp.at(v)));
        }
    }
    for v in (0..sp.nvars()).filter(|&v| (v % 3 != GOOD || sp.points[v / 3].last().unwrap().g != 0) && !covered[v]).take(3) {
        errors.push(format!("(3) {}: no counted dialogue covers it", sp.at(v)));
    }
    (pb.ds.len(), pb.counts.iter().filter(|c| **c).count(), errors)
}

/// `ae justify closed`: the closed form at 1..T rounds.
pub fn closed(o: &Opts) -> String {
    let mut out = format!("the enumeration against the closed form proved in ../lean/Justify.lean, 1..{} rounds, answerability, reliance\n", o.rounds);
    out += "(1) a dialogue counts if and only if it doesn't stand on the good or its robot would hold the good without\n";
    out += "    force when it begins (counts_iff)\n";
    out += "(2) every requirement keeps AE's verdict; (3) every resource in use is covered (verdict)\n\n";
    for t in 1..=o.rounds {
        let (n, c, errors) = closed_one(&Opts { rounds: t, standard: Standard::Answerability, defence: false, reliance: true, ..*o });
        writeln!(out, "{t} round{:<2} dialogues {n:>6}, counted {c:>6}: {}", if t == 1 { "" } else { "s" }, if errors.is_empty() { "holds" } else { "FAILS" }).unwrap();
        for e in errors {
            writeln!(out, "    {e}").unwrap();
        }
    }
    out
}

/// `ae justify premises`: what the model assumes.
pub fn premises() -> String {
    let mut out = String::from("standards of rational criticism (--standard; AE's is answerability, the rest are its rivals):\n");
    for s in STANDARDS {
        writeln!(out, "  {:<14} {}", s.name(), s.about()).unwrap();
    }
    out += "a world switch:\n";
    out += "  --copyable     the good can be copied: both may hold it at once, and using it doesn't exclude the other\n";
    out += "  --gifts        a round's changes of control may be gifts (`>`): a gift of the good lets it go to the receiver\n";
    out += "  --credit       a gift may be on credit (`?`) and paid for later (`$`); --retain: let go only when paid\n";
    out += "  --resets       a robot may be reset (`A~`), losing its memory; --lapse: a reset ends its dialogues\n";
    out += "a reading of answerability:\n";
    out += "  --defence      an aggressor can't object to being stopped: a robot that uses means another's counted dialogue protects can't count on its own body meanwhile\n";
    out += "                 (with one degree of force, taking control, forfeiture and proportionate defence coincide: ae justify force)\n";
    out += "facts about arguing:\n";
    out += "  own-body       a robot argues only while it controls its own body\n";
    out += "  roles          either robot may propose and criticise\n";
    out += "the premise on which property in goods depends (the report shows the model without it and with it):\n";
    out += "  reliance       arguing uses the good the robot holds\n";
    out
}

/// `ae justify [reflexive|horizon|closed|viable|premises] [options]`
pub fn run(args: &[String]) -> String {
    let (o, rest) = Opts::parse(args);
    if let Some(a) = rest.iter().find(|a| a.starts_with("--")) {
        eprintln!("ae justify: unknown option {a}");
        std::process::exit(2);
    }
    match rest.first().map(String::as_str) {
        None => report(&o),
        Some("reflexive") => reflexive(&o),
        Some("horizon") => horizon(&o),
        Some("closed") => closed(&o),
        Some("reliance") => reliance_test(&o),
        Some("force") => crate::force::report(o.rounds.min(4)),
        Some("drones") => crate::force::drones(o.rounds.min(4)),
        Some("fiduciary") => fiduciary(&o),
        Some("disputes") => disputes(&o),
        Some("firms") => firms(&o),
        Some("restitution") => crate::restitution::report(o.rounds),
        Some("compensation") => crate::restitution::compensation(o.rounds),
        Some("compensation3") => crate::restitution::compensation_three(),
        Some("priority") => crate::priority::report(o.rounds),
        Some("strangers") => crate::strangers::report(o.rounds),
        Some("consequences") => crate::consequences::report(o.rounds),
        Some("burdens") => crate::burdens::report(o.rounds),
        Some("promises") => promises(&o),
        Some("joint") => joint(&o),
        Some("labour") => labour(&o),
        Some("fraud") => fraud(&o),
        Some("imposed") => imposed(&o),
        Some("sale") => sale(&o),
        Some("capability") => capability(&o),
        Some("parties") => crate::parties::report(),
        Some("necessity") => crate::necessity::report(),
        Some("surplus") => crate::surplus::report(),
        Some("parts") => parts(&o),
        Some("premises") => premises(),
        Some("characterise") => crate::characterise::report(o.rounds),
        Some("openness") => crate::openness::report(o.rounds),
        Some("cotenancy") => crate::cotenancy::report(o.rounds),
        Some("reach") => crate::reach::report(),
        Some("duties") => crate::duties::report(),
        Some("wrongs") => crate::wrongs::report(),
        Some("second") => crate::second::report(),
        Some("together") => crate::together::report(),
        Some("union-table") => crate::wrongs::union_table(),
        Some("exec-table") => exec_table(),
        Some("labelled-table") => labelled_table(),
        Some("witnesses") => STANDARDS.iter().map(|&s| {
            let o = Opts { standard: s, rounds: 2, ..Opts::default() };
            let w = |o: &Opts| reflect(o).err().unwrap_or_else(|| "passes".into());
            format!("{}\n  coupled: {}\n  split:   {}\n", s.name(), w(&o), w(&Opts { split: true, ..o }))
        }).collect(),
        Some(x) => panic!("ae justify [reflexive|horizon|closed|reliance|force|drones|fiduciary|disputes|firms|restitution|compensation|compensation3|priority|strangers|consequences|burdens|promises|joint|labour|fraud|imposed|sale|capability|parties|necessity|surplus|parts|characterise|openness|reach|duties|wrongs|second|together|union-table|exec-table|witnesses|premises] [options], not {x}"),
    }
}

/// Golden files `justify_NAME.txt`: (name, arguments of `ae justify`).
pub const JOBS: [(&str, &str); 46] = [
    ("default", ""),
    ("rounds4", "--rounds 4"),
    ("defence", "--defence"),
    ("later", "--standard later"),
    ("actual", "--standard actual"),
    ("reflexive", "reflexive"),
    ("horizon", "--rounds 4 horizon"),
    ("closed", "--rounds 4 closed"),
    ("premises", "premises"),
    ("copyable", "--copyable"),
    ("gifts", "--gifts"),
    ("reliance", "reliance"),
    ("force", "force"),
    ("credit", "--credit"),
    ("resets", "--resets"),
    ("drones", "drones"),
    ("fiduciary", "fiduciary"),
    ("gifts4", "--gifts --rounds 4"),
    ("disputes", "disputes"),
    ("firms", "firms"),
    ("restitution", "restitution"),
    ("compensation", "--rounds 4 compensation"),
    ("compensation3", "compensation3"),
    ("priority", "--rounds 4 priority"),
    ("strangers", "strangers"),
    ("consequences", "--rounds 4 consequences"),
    ("burdens", "burdens"),
    ("promises", "promises"),
    ("capability", "capability"),
    ("parties", "parties"),
    ("necessity", "necessity"),
    ("surplus", "surplus"),
    ("parts", "parts"),
    ("joint", "joint"),
    ("labour", "labour"),
    ("fraud", "fraud"),
    ("imposed", "imposed"),
    ("sale", "sale"),
    ("characterise", "--rounds 5 characterise"),
    ("openness", "--rounds 4 openness"),
    ("cotenancy", "--rounds 4 cotenancy"),
    ("reach", "reach"),
    ("duties", "duties"),
    ("wrongs", "wrongs"),
    ("second", "second"),
    ("together", "together"),
];

pub fn golden(args: &str) -> String {
    let a: Vec<String> = args.split_whitespace().map(String::from).collect();
    format!("# justify {args}\n{}", run(&a))
}

#[cfg(test)]
mod job_names {
    /// Two jobs with one name would write one golden file, and one report would go unchecked.
    #[test]
    fn differ() {
        let mut names: Vec<_> = super::JOBS.iter().map(|j| j.0).collect();
        names.sort();
        let n = names.len();
        names.dedup();
        assert_eq!(names.len(), n);
    }
}
