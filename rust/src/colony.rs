//! `ae colony`: a small roguelike world for what the kernel engine has no state for: places and first use, a
//! forum used by turns, being silenced, hunger, guardians, and passing from robot to drone to good and back.
//!
//! For showing and for finding cases to review, not for proving. The rules here are the ledger's
//! (../docs/premises.md), written out by hand for this world: each verdict cites the results it applies, and what
//! no row was found for is logged as `review`. No claim of the docs may rest on it.
//!
//! Everything that changes the world is an act, and an act is a line of text (`Vex takes 3 ore from Ada`,
//! `world wears Ada 7`). `World::act` applies one, judges it, and is deterministic; so is `World::tick`, which
//! ends a turn. Chance is only in what the characters choose (colony_mind.rs), so a log replays exactly, and an
//! edited log is another history (colony_play.rs).
//!
//! What anyone may do turns on what it saw: a wrong is known to those within `SIGHT` of it.

use crate::colony_law::{crossing, Kind, Passage, Role};
use std::collections::BTreeSet;
use std::fmt;

pub const W: u8 = 48;
pub const H: u8 = 14;
/// How far a unit goes in a turn, and how far it sees.
pub const SPEED: u32 = 8;
pub const SIGHT: u8 = 7;
/// Charge from one cell, the most a unit stores, and the longest dearth a careful robot keeps cells for, in turns.
pub const CELL: i32 = 12;
pub const FULL: i32 = 30;
pub const DEARTH: i32 = 24;
/// With this little charge and no cell, one is about to run down.
pub const LOW: i32 = 5;
/// Below the first a robot has lost the faculty to argue; at 0 it is gone for good.
pub const FACULTY: i32 = 25;
/// Below this a robot that wears turns on others; repaired past the second it is itself again.
pub const BENT: i32 = 50;
pub const MENDED: i32 = 70;
/// What somebody asks to take a drone in (#189), and what mending a wound costs (#119), in ore.
pub const ASK: u32 = 4;
pub const WOUND: u32 = 2;

pub type Id = usize;
pub type Pos = (u8, u8);

pub const NAMES: [&str; 26] = [
    "Ada", "Bix", "Cog", "Dot", "Eli", "Fay", "Gus", "Hex", "Ivo", "Jax", "Kit", "Lux", "Moe", "Nia", "Oz", "Pip", "Quo", "Rex", "Sol", "Tik", "Una", "Vex", "Wyn", "Xan", "Yao", "Zed",
];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Temper {
    Settler,
    Trader,
    Guard,
    Carer,
    Talker,
    Thief,
    Brute,
    Schemer,
    Tyrant,
}
use Temper::*;

pub const SOUND: [Temper; 5] = [Settler, Trader, Guard, Carer, Talker];
pub const ILL: [Temper; 4] = [Thief, Brute, Schemer, Tyrant];

impl Temper {
    pub fn name(self) -> &'static str {
        ["settler", "trader", "guard", "carer", "talker", "thief", "brute", "schemer", "tyrant"][self as usize]
    }
    fn parse(s: &str) -> Option<Temper> {
        SOUND.into_iter().chain(ILL).find(|t| t.name() == s)
    }
    pub fn ill(self) -> bool {
        ILL.contains(&self)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stuff {
    Ore,
    Cells,
}

impl Stuff {
    fn name(self) -> &'static str {
        ["ore", "cells"][self as usize]
    }
    fn parse(s: &str) -> Option<Stuff> {
        [Stuff::Ore, Stuff::Cells].into_iter().find(|x| x.name() == s)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Blow {
    Misses,
    Wounds,
    Ends,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ground {
    Rock,
    Floor,
    Vein,
    Plot,
    /// the covenant's open room (R18′): nobody's, used by turns
    Room,
}

#[derive(Clone, Debug)]
pub struct Tile {
    pub ground: Ground,
    pub owner: Option<Id>,
    /// a mere mark, which gives nothing
    pub mark: Option<Id>,
    /// what grows here
    pub crop: u32,
    /// goods lying here, nobody's: ore, cells
    pub pile: [u32; 2],
    /// whoever killed the last owner may not have what it left (#148, #152)
    pub barred: Option<Id>,
}

#[derive(Clone, Debug)]
pub struct Unit {
    pub name: &'static str,
    pub temper: Temper,
    /// what wear has made of it, until it is mended
    pub bent: Option<Temper>,
    pub at: Pos,
    /// the place it came with (#154)
    pub ship: Pos,
    pub mind: i32,
    pub kind: Kind,
    pub charge: i32,
    pub goods: [u32; 2],
    pub guardian: Option<Id>,
    /// the turn it was taken in, or held
    pub since: u32,
    /// a guardian that broke its duty: it answers for the drone until somebody takes it in (#188)
    pub left_by: Option<Id>,
    /// ore held for a drone (#189)
    pub trust: u32,
    pub held: Option<Id>,
    /// it was free and had cells when the turn began, so it could have fed somebody
    pub had: bool,
    /// its holder had no ground left at the end of the last turn, and has this one to let it go
    pub overdue: bool,
    pub gagged: Option<Id>,
    /// aiming at somebody, and whether it was asked to stand down
    pub aims: Option<Id>,
    pub asked: bool,
    /// it gave up its means to attack, for all to see (#169)
    pub disarmed: bool,
    /// a good: whose it is, and who ended it
    pub owner: Option<Id>,
    pub ended_by: Option<Id>,
    pub heir: Option<Id>,
    /// its deposit with the covenant, if it is a member
    pub deposit: Option<u32>,
    pub cut: BTreeSet<Id>,
}

impl Unit {
    pub fn now(&self) -> Temper {
        self.bent.unwrap_or(self.temper)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum What {
    Taking,
    Threat,
    Attack,
    Killing,
    Seizure,
    Gag,
    Trespass,
    Breach,
    Excess,
    Meddling,
}

impl What {
    pub fn name(self) -> &'static str {
        ["taking", "threat", "attack on a life", "killing", "seizure", "silencing", "trespass", "breach", "excess force", "meddling"][self as usize]
    }
    /// an attack on a life, for which its doer may be held while it is open whether it is over (#131, #166, #169)
    pub fn life(self) -> bool {
        matches!(self, What::Attack | What::Killing | What::Seizure)
    }
}

#[derive(Clone, Debug)]
pub struct Wrong {
    pub turn: u32,
    pub what: What,
    /// who did it, who answers for it (its guardian or whoever sent it), and to whom
    pub hand: Id,
    pub by: Option<Id>,
    pub to: Id,
    pub owed: [u32; 2],
    pub seen: BTreeSet<Id>,
    pub mistake: bool,
    /// its doer would surely have run down without what it took: no leave to take it, and no loss to give it back (#237)
    pub need: bool,
    pub heard: bool,
    /// it goes on: a gag, a hold, an attack nobody has seen to be over
    pub lasts: bool,
    /// goods passed on, out of the creditor's reach: the claim goes along (#129)
    pub follows: Option<Id>,
    pub closed: Option<&'static str>,
}

/// A guard, whom it guards, and the turn it ends.
#[derive(Clone, Debug)]
pub struct Pact {
    pub guard: Id,
    pub client: Id,
    pub until: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tag {
    Right,
    Wrong,
    /// left to agreement or convention
    Agreed,
    Note,
    /// a unit passed from one kind to another in a role the ledger speaks of
    Passage,
    /// no row was found for this
    Review,
    /// the ledger's verdict, and somebody dies or loses by it
    Hard,
    /// the simulator contradicts itself
    Broken,
    Impossible,
}

impl Tag {
    pub fn name(self) -> &'static str {
        ["right", "wrong", "agreed", "note", "passage", "review", "hard", "BROKEN", "impossible"][self as usize]
    }
}

/// What came of an act: a verdict or a consequence, with the ledger rows it applies.
#[derive(Clone, Debug)]
pub struct Line {
    pub tag: Tag,
    /// a short key, to count cases of one sort over many runs
    pub key: String,
    pub text: String,
    pub cite: &'static str,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Act {
    // the world's
    Wears(Id, i32),
    Revives(Id),
    Lands(Temper, Pos),
    // a unit's
    Goes(Pos),
    Uses(Pos),
    Marks(Pos),
    Leaves(Pos),
    Gathers(Pos),
    Eats,
    Gives(u32, Stuff, Id),
    Sells(u32, Id, u32),
    Takes(u32, Stuff, Id, bool),
    Demands(u32, Stuff, Id),
    Strikes(Id, Blow),
    Aims(Id),
    Asks(Id),
    StandsDown,
    Refuses,
    Disarms,
    Holds(Id),
    Releases(Id),
    Gags(Id),
    Frees(Id),
    Accuses(Id),
    Cuts(Id),
    Queues,
    /// argue in the open room: about wrong number k, or a thesis
    Speaks(Option<usize>),
    Repays(usize),
    Pardons(usize),
    Collects(usize),
    Adopts(Id),
    Hands(Id, Id),
    Abandons(Id),
    Repairs(Id),
    Harms(Id),
    Sends(Id, u32, Stuff, Id),
    Builds(Pos),
    TakesUp(Id),
    Scraps(Id),
    Wills(Id),
    Hires(Id, u32),
    Joins,
    Quits,
}

/// Who acts (None: the world), and what it does.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Step {
    pub who: Option<Id>,
    pub act: Act,
}

impl fmt::Display for Step {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let n = |u: Id| NAMES[u];
        write!(f, "{} ", self.who.map_or("world", n))?;
        match &self.act {
            Act::Wears(u, k) => write!(f, "wears {} {k}", n(*u)),
            Act::Revives(u) => write!(f, "revives {}", n(*u)),
            Act::Lands(t, p) => write!(f, "lands {} {},{}", t.name(), p.0, p.1),
            Act::Goes(p) => write!(f, "goes {},{}", p.0, p.1),
            Act::Uses(p) => write!(f, "uses {},{}", p.0, p.1),
            Act::Marks(p) => write!(f, "marks {},{}", p.0, p.1),
            Act::Leaves(p) => write!(f, "leaves {},{}", p.0, p.1),
            Act::Gathers(p) => write!(f, "gathers {},{}", p.0, p.1),
            Act::Eats => write!(f, "eats"),
            Act::Gives(k, s, u) => write!(f, "gives {k} {} to {}", s.name(), n(*u)),
            Act::Sells(k, u, o) => write!(f, "sells {k} cells to {} for {o} ore", n(*u)),
            Act::Takes(k, s, u, m) => write!(f, "takes {k} {} from {}{}", s.name(), n(*u), if *m { " by mistake" } else { "" }),
            Act::Demands(k, s, u) => write!(f, "demands {k} {} from {}", s.name(), n(*u)),
            Act::Strikes(u, b) => write!(f, "strikes {} and {}", n(*u), ["misses", "wounds", "ends"][*b as usize]),
            Act::Aims(u) => write!(f, "aims at {}", n(*u)),
            Act::Asks(u) => write!(f, "asks {} to stand down", n(*u)),
            Act::StandsDown => write!(f, "stands down"),
            Act::Refuses => write!(f, "refuses"),
            Act::Disarms => write!(f, "disarms"),
            Act::Holds(u) => write!(f, "holds {}", n(*u)),
            Act::Releases(u) => write!(f, "releases {}", n(*u)),
            Act::Gags(u) => write!(f, "gags {}", n(*u)),
            Act::Frees(u) => write!(f, "frees {}", n(*u)),
            Act::Accuses(u) => write!(f, "accuses {}", n(*u)),
            Act::Cuts(u) => write!(f, "cuts {}", n(*u)),
            Act::Queues => write!(f, "queues"),
            Act::Speaks(None) => write!(f, "speaks"),
            Act::Speaks(Some(k)) => write!(f, "speaks {k}"),
            Act::Repays(k) => write!(f, "repays {k}"),
            Act::Pardons(k) => write!(f, "pardons {k}"),
            Act::Collects(k) => write!(f, "collects {k}"),
            Act::Adopts(u) => write!(f, "adopts {}", n(*u)),
            Act::Hands(u, v) => write!(f, "hands {} to {}", n(*u), n(*v)),
            Act::Abandons(u) => write!(f, "abandons {}", n(*u)),
            Act::Repairs(u) => write!(f, "repairs {}", n(*u)),
            Act::Harms(u) => write!(f, "harms {}", n(*u)),
            Act::Sends(u, k, s, v) => write!(f, "sends {} to take {k} {} from {}", n(*u), s.name(), n(*v)),
            Act::Builds(p) => write!(f, "builds {},{}", p.0, p.1),
            Act::TakesUp(u) => write!(f, "takes-up {}", n(*u)),
            Act::Scraps(u) => write!(f, "scraps {}", n(*u)),
            Act::Wills(u) => write!(f, "wills {}", n(*u)),
            Act::Hires(u, o) => write!(f, "hires {} for {o} ore", n(*u)),
            Act::Joins => write!(f, "joins"),
            Act::Quits => write!(f, "quits"),
        }
    }
}

impl Step {
    /// The step a line of text says, as `Display` writes it.
    pub fn parse(line: &str) -> Result<Step, String> {
        let t: Vec<&str> = line.split_whitespace().collect();
        let bad = || format!("can't read \"{}\"", line.trim());
        let unit = |i: usize| t.get(i).and_then(|s| NAMES.iter().position(|n| n == s)).ok_or_else(|| format!("no unit \"{}\" in \"{}\"", t.get(i).unwrap_or(&""), line.trim()));
        let num = |i: usize| t.get(i).and_then(|s| s.parse::<u32>().ok()).ok_or_else(bad);
        let stuff = |i: usize| t.get(i).and_then(|s| Stuff::parse(s)).ok_or_else(bad);
        let pos = |i: usize| -> Result<Pos, String> {
            let (x, y) = t.get(i).and_then(|s| s.split_once(',')).ok_or_else(bad)?;
            let p = (x.parse().map_err(|_| bad())?, y.parse().map_err(|_| bad())?);
            if p.0 < W && p.1 < H { Ok(p) } else { Err(format!("{x},{y} is off the map")) }
        };
        let world = t.first() == Some(&"world");
        let who = if world { None } else { Some(unit(0)?) };
        let act = match (world, *t.get(1).ok_or_else(bad)?) {
            (true, "wears") => Act::Wears(unit(2)?, num(3)? as i32),
            (true, "revives") => Act::Revives(unit(2)?),
            (true, "lands") => Act::Lands(t.get(2).and_then(|s| Temper::parse(s)).ok_or_else(bad)?, pos(3)?),
            (true, _) => return Err(bad()),
            (_, "goes") => Act::Goes(pos(2)?),
            (_, "uses") => Act::Uses(pos(2)?),
            (_, "marks") => Act::Marks(pos(2)?),
            (_, "leaves") => Act::Leaves(pos(2)?),
            (_, "gathers") => Act::Gathers(pos(2)?),
            (_, "eats") => Act::Eats,
            (_, "gives") => Act::Gives(num(2)?, stuff(3)?, unit(5)?),
            (_, "sells") => Act::Sells(num(2)?, unit(5)?, num(7)?),
            (_, "takes") => Act::Takes(num(2)?, stuff(3)?, unit(5)?, t.get(6) == Some(&"by")),
            (_, "demands") => Act::Demands(num(2)?, stuff(3)?, unit(5)?),
            (_, "strikes") => Act::Strikes(
                unit(2)?,
                match t.get(4) {
                    Some(&"misses") => Blow::Misses,
                    Some(&"wounds") => Blow::Wounds,
                    Some(&"ends") => Blow::Ends,
                    _ => return Err(bad()),
                },
            ),
            (_, "aims") => Act::Aims(unit(3)?),
            (_, "asks") => Act::Asks(unit(2)?),
            (_, "stands") => Act::StandsDown,
            (_, "refuses") => Act::Refuses,
            (_, "disarms") => Act::Disarms,
            (_, "holds") => Act::Holds(unit(2)?),
            (_, "releases") => Act::Releases(unit(2)?),
            (_, "gags") => Act::Gags(unit(2)?),
            (_, "frees") => Act::Frees(unit(2)?),
            (_, "accuses") => Act::Accuses(unit(2)?),
            (_, "cuts") => Act::Cuts(unit(2)?),
            (_, "queues") => Act::Queues,
            (_, "speaks") => Act::Speaks(if t.len() > 2 { Some(num(2)? as usize) } else { None }),
            (_, "repays") => Act::Repays(num(2)? as usize),
            (_, "pardons") => Act::Pardons(num(2)? as usize),
            (_, "collects") => Act::Collects(num(2)? as usize),
            (_, "adopts") => Act::Adopts(unit(2)?),
            (_, "hands") => Act::Hands(unit(2)?, unit(4)?),
            (_, "abandons") => Act::Abandons(unit(2)?),
            (_, "repairs") => Act::Repairs(unit(2)?),
            (_, "harms") => Act::Harms(unit(2)?),
            (_, "sends") => Act::Sends(unit(2)?, num(5)?, stuff(6)?, unit(8)?),
            (_, "builds") => Act::Builds(pos(2)?),
            (_, "takes-up") => Act::TakesUp(unit(2)?),
            (_, "scraps") => Act::Scraps(unit(2)?),
            (_, "wills") => Act::Wills(unit(2)?),
            (_, "hires") => Act::Hires(unit(2)?, num(4)?),
            (_, "joins") => Act::Joins,
            (_, "quits") => Act::Quits,
            _ => return Err(bad()),
        };
        Ok(Step { who, act })
    }
}

#[derive(Clone, Debug)]
pub struct World {
    pub turn: u32,
    pub tiles: Vec<Tile>,
    pub units: Vec<Unit>,
    pub wrongs: Vec<Wrong>,
    pub pacts: Vec<Pact>,
    /// who waits for a turn in the open room; the first may speak
    pub queue: Vec<Id>,
    /// ore and cells brought in or made, and used up: what is about must be the difference
    pub made: [u32; 2],
    pub spent: [u32; 2],
    /// what came of the acts since it was last emptied
    pub out: Vec<Line>,
}

pub fn far(a: Pos, b: Pos) -> u8 {
    a.0.abs_diff(b.0).max(a.1.abs_diff(b.1))
}

type Done = Result<(), String>;

impl World {
    pub fn tile(&self, p: Pos) -> &Tile {
        &self.tiles[p.1 as usize * W as usize + p.0 as usize]
    }
    pub fn tile_mut(&mut self, p: Pos) -> &mut Tile {
        &mut self.tiles[p.1 as usize * W as usize + p.0 as usize]
    }
    pub fn places() -> impl Iterator<Item = Pos> {
        (0..H).flat_map(|y| (0..W).map(move |x| (x, y)))
    }
    pub fn robots(&self) -> impl Iterator<Item = Id> + '_ {
        (0..self.units.len()).filter(|&u| self.units[u].kind == Kind::Robot)
    }
    pub fn near(&self, a: Id, b: Id) -> bool {
        far(self.units[a].at, self.units[b].at) <= 2
    }
    /// A robot that can act on others now.
    pub fn free(&self, u: Id) -> bool {
        self.units[u].kind == Kind::Robot && self.units[u].held.is_none()
    }
    /// Whose turn it is to speak in the open room: the first that is there and has a voice.
    pub fn floor(&self) -> Option<Id> {
        self.queue.iter().copied().find(|&q| self.units[q].gagged.is_none() && self.tile(self.units[q].at).ground == Ground::Room)
    }
    /// The places u reaches this turn without crossing what is another's, with their distance.
    pub fn reach(&self, u: Id, steps: u32) -> Vec<(Pos, u32)> {
        let mut dist = vec![u32::MAX; self.tiles.len()];
        let at = self.units[u].at;
        let i = |p: Pos| p.1 as usize * W as usize + p.0 as usize;
        dist[i(at)] = 0;
        let mut out = vec![(at, 0)];
        let mut k = 0;
        while k < out.len() {
            let (p, d) = out[k];
            k += 1;
            if d == steps {
                continue;
            }
            for (dx, dy) in [(1, 0), (-1, 0), (0, 1), (0, -1)] {
                let (x, y) = (p.0 as i32 + dx, p.1 as i32 + dy);
                if x < 0 || y < 0 || x >= W as i32 || y >= H as i32 {
                    continue;
                }
                let q = (x as u8, y as u8);
                if dist[i(q)] == u32::MAX && self.tile(q).ground != Ground::Rock && self.tile(q).owner.is_none_or(|o| o == u) {
                    dist[i(q)] = d + 1;
                    out.push((q, d + 1));
                }
            }
        }
        out
    }

    // ------------------------------------------------------------ what the rules ask

    /// Cells u could part with and still outlast the longest dearth: what it may choose to sell or give. Nobody
    /// else may take them for that (#237).
    pub fn spare(&self, u: Id) -> u32 {
        let keep = ((DEARTH - self.units[u].charge).max(0) as u32).div_ceil(CELL as u32);
        self.units[u].goods[1].saturating_sub(keep)
    }
    /// u surely dies soon without somebody else's cells: it has none, and none is open to it.
    pub fn starving(&self, u: Id) -> bool {
        let x = &self.units[u];
        x.kind != Kind::Good && x.charge <= LOW && x.goods[1] == 0 && !self.reach(u, SPEED).iter().any(|&(p, _)| self.food_at(u, p))
    }
    /// To take back what `from` took in this wrong puts it just where it would have been without that, though it
    /// starves (#237, #246): it would have had nothing, and still has the very cells. Once it has lived on them nobody
    /// can be sure what would have become of it, and the doubt is for the one that is touched (#248).
    pub fn puts_back(&self, w: &Wrong, from: Id) -> bool {
        w.need && w.hand == from && self.turn <= w.turn + LOW as u32
    }
    /// Food at p that u may have: a crop that is its own or nobody's, or cells lying there.
    pub fn food_at(&self, u: Id, p: Pos) -> bool {
        let t = self.tile(p);
        t.crop > 0 && t.owner.is_none_or(|o| o == u) && t.barred != Some(u) || t.pile[1] > 0 && t.barred != Some(u)
    }
    /// It is seen that u's attack is over: it gave up its means, or the fault that drove it was mended (#169, #203).
    pub fn cleared(&self, u: Id, w: &Wrong) -> bool {
        self.units[u].disarmed || w.mistake && self.units[u].bent.is_none()
    }
    /// Why `by` may hold t, from what it saw, and the rows that say so. None: it may not.
    pub fn hold_ground(&self, by: Id, t: Id) -> Option<(&'static str, &'static str)> {
        let x = &self.units[t];
        if x.kind == Kind::Drone {
            return Some(("a drone may be held on a doubt", "#188"));
        }
        // a guardian's goods answer for its drone, and its body only for its own orders (#190)
        let seen = |w: &&Wrong| w.closed.is_none() && w.hand == t && w.seen.contains(&by);
        if self.wrongs.iter().filter(seen).any(|w| w.what.life() && w.lasts && !self.cleared(t, w)) {
            return Some(("it is open whether its attack on a life is over", "#169"));
        }
        if self.wrongs.iter().filter(seen).any(|w| w.what == What::Gag && w.lasts) {
            return Some(("it is keeping somebody silent", "#36"));
        }
        // a thief, until it gives the thing back: something it can do, so it must have something
        if self.wrongs.iter().filter(seen).any(|w| w.what == What::Taking && !w.mistake && (0..2).any(|s| w.owed[s] > 0 && x.goods[s] > 0)) {
            return Some(("until it gives back what it took", "#169"));
        }
        None
    }
    /// Who answers for what u does (#188): itself, or for a drone its guardian, or the one that left it.
    fn answers(&self, u: Id) -> Option<Id> {
        match self.units[u].kind {
            Kind::Robot => Some(u),
            _ => self.units[u].guardian.or(self.units[u].left_by),
        }
    }
    /// Somebody else is there to help hold t.
    fn helped(&self, by: Id, t: Id) -> bool {
        self.robots().any(|h| h != by && h != t && self.free(h) && far(self.units[h].at, self.units[t].at) <= 3 && !self.units[h].now().ill())
    }

    // ------------------------------------------------------------ records

    pub fn say(&mut self, tag: Tag, key: &str, text: String, cite: &'static str) {
        self.out.push(Line { tag, key: key.to_string(), text, cite });
    }
    fn right(&mut self, text: &str, cite: &'static str) {
        self.say(Tag::Right, "right", text.to_string(), cite);
    }

    /// Record a wrong by `hand` to `to`, with who saw it and who answers for it.
    #[allow(clippy::too_many_arguments)]
    fn wrong(&mut self, hand: Id, to: Id, what: What, owed: [u32; 2], lasts: bool, mistake: bool, why: &str, cite: &'static str) -> usize {
        let by = self.answers(hand);
        let (a, b) = (self.units[hand].at, self.units[to].at);
        let mut seen: BTreeSet<Id> = self.robots().filter(|&u| far(self.units[u].at, a).min(far(self.units[u].at, b)) <= SIGHT).collect();
        seen.insert(hand);
        self.units[hand].overdue = false; // whoever holds it has a new ground
        self.wrongs.push(Wrong { turn: self.turn, what, hand, by, to, owed, seen, mistake, need: false, heard: false, lasts, follows: None, closed: None });
        let k = self.wrongs.len() - 1;
        let others = self.wrongs[k].seen.iter().filter(|&&u| u != hand && u != to).count();
        let who = match by {
            Some(b) if b != hand => format!("; {} answers for {}", NAMES[b], NAMES[hand]),
            _ => String::new(),
        };
        let owes = if owed == [0, 0] { String::new() } else { format!("; {} owed", amount(owed)) };
        self.say(Tag::Wrong, what.name(), format!("wrong {k}: {}, {why}{owes}{who}; seen by {others} other{}", what.name(), if others == 1 { "" } else { "s" }), cite);
        if by == Some(to) {
            self.wrongs[k].closed = Some("its own guardian's loss");
        } else if by.is_none() {
            self.wrongs[k].closed = Some("nobody answers for it");
            self.say(Tag::Hard, "nobody answers", format!("{} is a drone nobody guards and nobody left: the loss lies where it falls", NAMES[hand]), "#155 #189");
        }
        k
    }

    /// Close what is settled: nothing owed, nothing going on, and a silenced one heard (#208).
    fn close(&mut self) {
        for k in 0..self.wrongs.len() {
            let w = &self.wrongs[k];
            if w.closed.is_some() {
                continue;
            }
            // a hold goes on as long as it is held, whatever else is seen
            let holds = w.what == What::Seizure && self.units[w.to].held == Some(w.hand);
            let over = !w.lasts || !holds && w.what.life() && w.by.is_some_and(|b| self.cleared(b, w));
            if over && w.owed == [0, 0] && (w.what != What::Gag || w.heard) {
                self.wrongs[k].lasts = false;
                self.wrongs[k].closed = Some("settled");
                self.say(Tag::Note, "settled", format!("wrong {k} is settled"), "");
            }
        }
    }

    fn give(&mut self, from: Id, to: Id, s: Stuff, k: u32) -> u32 {
        let k = k.min(self.units[from].goods[s as usize]);
        self.units[from].goods[s as usize] -= k;
        self.units[to].goods[s as usize] += k;
        k
    }

    /// Goods pass from a debtor: as far as what it keeps falls short of what it owes, the claim goes along (#129).
    fn follow(&mut self, from: Id, to: Id) {
        for k in 0..self.wrongs.len() {
            let w = &self.wrongs[k];
            if w.closed.is_some() || w.by != Some(from) || w.to == to || w.follows.is_some() || !w.seen.contains(&to) {
                continue;
            }
            if (0..2).any(|s| self.units[from].goods[s] < w.owed[s]) {
                self.wrongs[k].follows = Some(to);
                self.say(Tag::Note, "claim follows", format!("what {} keeps doesn't cover wrong {k}: {} knew of it, and answers for the rest up to what it got", NAMES[from], NAMES[to]), "#129");
            }
        }
    }

    // ------------------------------------------------------------ passing from one kind to another

    pub fn roles(&self, u: Id) -> Vec<Role> {
        let mut v = vec![];
        let x = &self.units[u];
        let mut add = |c: bool, r: Role| {
            if c {
                v.push(r)
            }
        };
        let open = || self.wrongs.iter().filter(|w| w.closed.is_none());
        add(open().any(|w| w.by == Some(u) && w.owed != [0, 0]), Role::Debtor);
        add(open().any(|w| w.hand == u && w.what.life() && w.lasts), Role::Attacker);
        add(open().any(|w| w.to == u), Role::Victim);
        add(self.units.iter().any(|y| y.guardian == Some(u)), Role::Guardian);
        add(x.guardian.is_some(), Role::Ward);
        add(self.units.iter().any(|y| y.held == Some(u)), Role::Holder);
        add(x.held.is_some(), Role::Held);
        add(self.units.iter().any(|y| y.gagged == Some(u)), Role::Gagger);
        add(x.gagged.is_some(), Role::Gagged);
        add(self.tiles.iter().any(|t| t.owner == Some(u)), Role::Owner);
        add(x.deposit.is_some(), Role::Member);
        add(self.pacts.iter().any(|p| p.guard == u), Role::Guard);
        add(self.pacts.iter().any(|p| p.client == u), Role::Client);
        add(x.owner.is_some(), Role::Owned);
        add(x.ended_by.is_some(), Role::Killed);
        add(x.trust > 0, Role::Trust);
        v
    }

    /// Change u's mind, and its kind with it. `by`: who did it, if anyone.
    fn set_mind(&mut self, u: Id, mind: i32, by: Option<Id>) {
        let was = self.units[u].kind;
        self.units[u].mind = mind.clamp(0, 100);
        let m = self.units[u].mind;
        let is = if m == 0 { Kind::Good } else if m < FACULTY { Kind::Drone } else { Kind::Robot };
        if m >= MENDED && self.units[u].bent.take().is_some() {
            self.say(Tag::Note, "mended", format!("{} is itself again: the fault is mended", NAMES[u]), "#203");
            // it has a turn to let go of whom it holds
            self.units.iter_mut().filter(|x| x.held == Some(u)).for_each(|x| x.overdue = false);
        }
        if is == was {
            return;
        }
        let roles = self.roles(u);
        let pass = Passage { from: was, to: is };
        self.say(Tag::Note, "kind", format!("{} was a {} and is a {} now", NAMES[u], was.name(), is.name()), "#188");
        for r in roles {
            let key = format!("{} -> {} as {}", was.name(), is.name(), r.name());
            match crossing(pass, r) {
                Some((text, cite)) => self.say(Tag::Passage, &key, format!("{} as {}: {text}", NAMES[u], r.name()), cite),
                None => self.say(Tag::Review, &key, format!("{} passes from {} to {} as {}: no row was found that says what follows", NAMES[u], was.name(), is.name(), r.name()), ""),
            }
        }
        self.units[u].kind = is;
        self.units[u].aims = None;
        self.queue.retain(|&q| q != u);
        self.pacts.retain(|p| p.guard != u && p.client != u);
        if is != Kind::Robot {
            // its hold and its gag need somebody that acts; its drones have no guardian, and nobody broke anything
            for y in self.units.iter_mut() {
                if y.held == Some(u) {
                    y.held = None;
                }
                if y.gagged == Some(u) {
                    y.gagged = None;
                }
                if y.guardian == Some(u) {
                    y.guardian = None;
                }
            }
            for w in self.wrongs.iter_mut().filter(|w| w.hand == u && matches!(w.what, What::Gag | What::Breach | What::Seizure)) {
                w.lasts = false;
            }
        }
        match is {
            Kind::Robot => {
                // custody ends; what was held for it is its own
                let x = &mut self.units[u];
                x.goods[0] += std::mem::take(&mut x.trust);
                (x.guardian, x.left_by) = (None, None);
            }
            Kind::Drone if was == Kind::Good => {
                // whoever owned the body has it in custody from here on (#145)
                let owner = self.units[u].owner.take().filter(|&o| self.units[o].kind == Kind::Robot);
                self.units[u].guardian = owner;
                self.units[u].charge = CELL;
                self.units[u].ended_by = None;
            }
            Kind::Drone => {}
            Kind::Good => self.estate(u, by),
        }
        self.close();
    }

    /// u is gone for good: its goods meet the claims on it in turn (#136), the rest goes to its heir, or lies open
    /// to all but whoever ended it (#137, #148, #152).
    fn estate(&mut self, u: Id, by: Option<Id>) {
        {
            let x = &mut self.units[u];
            (x.held, x.gagged, x.guardian, x.left_by, x.ended_by, x.charge) = (None, None, None, None, by, 0);
            x.goods[0] += std::mem::take(&mut x.trust) + x.deposit.take().unwrap_or(0);
        }
        for w in self.wrongs.iter_mut().filter(|w| w.hand == u) {
            w.lasts = false; // others can tell that it does nothing more (#134)
        }
        for k in 0..self.wrongs.len() {
            if self.wrongs[k].closed.is_some() || self.wrongs[k].by != Some(u) {
                continue;
            }
            self.pay(k, u);
            self.wrongs[k].lasts = false;
            if self.wrongs[k].owed != [0, 0] && self.wrongs[k].follows.is_none() {
                let left = self.wrongs[k].owed;
                self.wrongs[k].closed = Some("its doer is gone and left too little");
                self.say(Tag::Hard, "estate too small", format!("{} left too little for wrong {k}: {} stays lost", NAMES[u], amount(left)), "#136 #155");
            }
        }
        let heir = self.units[u].heir.filter(|&h| self.units[h].kind == Kind::Robot && Some(h) != by && h != u);
        let at = self.units[u].at;
        let goods = std::mem::take(&mut self.units[u].goods);
        match heir {
            Some(h) => {
                (0..2).for_each(|s| self.units[h].goods[s] += goods[s]);
                self.units[u].owner = Some(h);
            }
            None => {
                let t = self.tile_mut(at);
                (0..2).for_each(|s| t.pile[s] += goods[s]);
                t.barred = by.or(t.barred);
            }
        }
        for t in self.tiles.iter_mut().filter(|t| t.owner == Some(u)) {
            (t.owner, t.barred) = (heir, if heir.is_none() { by } else { None });
        }
        let mut lapsed = 0;
        for w in self.wrongs.iter_mut().filter(|w| w.closed.is_none() && w.to == u) {
            match heir {
                Some(h) if w.by != Some(h) => w.to = h,
                // nobody claims, and yet an attacker on a life may be held while it is open that it goes on (#169)
                _ if w.what.life() && w.lasts => {
                    w.owed = [0, 0];
                    lapsed += 1;
                }
                _ => {
                    w.closed = Some("nobody is left to claim it");
                    lapsed += 1;
                }
            }
        }
        let where_to = heir.map_or("lies open to whoever uses it first".into(), |h| format!("goes to {}, its heir", NAMES[h]));
        let bar = if heir.is_none() { by.map_or(String::new(), |b| format!(", but never to {}, who ended it", NAMES[b])) } else { String::new() };
        self.say(Tag::Note, "estate", format!("what {} had ({}) {where_to}{bar}", NAMES[u], amount(goods)), "#137 #148");
        if lapsed > 0 {
            self.say(Tag::Hard, "claim without a claimant", format!("{lapsed} claim(s) of {}'s end: no heir is left to make them", NAMES[u]), "kernel.md §3.5");
        }
    }

    /// `from` pays what it can of wrong k: to its victim, or for a drone into its trust.
    fn pay(&mut self, k: usize, from: Id) {
        let to = self.wrongs[k].to;
        for s in [Stuff::Ore, Stuff::Cells] {
            let want = self.wrongs[k].owed[s as usize];
            let n = self.give(from, to, s, want);
            self.wrongs[k].owed[s as usize] -= n;
            if s == Stuff::Ore && self.units[to].kind == Kind::Drone {
                self.units[to].goods[0] -= n;
                self.units[to].trust += n;
            }
        }
    }

    // ------------------------------------------------------------ acts

    /// Apply one step and judge it. An error means it can't be done here, and nothing changed.
    pub fn act(&mut self, step: &Step) -> Done {
        match step.who {
            None => self.world_act(&step.act)?,
            Some(u) => {
                if u >= self.units.len() {
                    return Err(format!("{} hasn't landed", NAMES[u]));
                }
                if let Some(v) = target(&step.act) {
                    if v >= self.units.len() {
                        return Err(format!("{} hasn't landed", NAMES[v]));
                    }
                    if v == u && !matches!(step.act, Act::Repairs(_)) {
                        return Err("it can't do that to itself".into());
                    }
                }
                if self.units[u].kind == Kind::Good {
                    return Err(format!("{} is a good, and does nothing", NAMES[u]));
                }
                // a held one may still eat, answer, give back, give up its means, let go of others, and speak
                let hands = !matches!(step.act, Act::Eats | Act::StandsDown | Act::Refuses | Act::Disarms | Act::Releases(_) | Act::Repays(_) | Act::Pardons(_) | Act::Speaks(_) | Act::Repairs(_) | Act::Accuses(_) | Act::Cuts(_) | Act::Wills(_));
                if hands && self.units[u].held.is_some() {
                    return Err(format!("{} is held", NAMES[u]));
                }
                let words = matches!(step.act, Act::Speaks(_) | Act::Accuses(_) | Act::Asks(_) | Act::Queues | Act::Wills(_));
                if words && self.units[u].gagged.is_some() {
                    return Err(format!("{} is gagged", NAMES[u]));
                }
                self.unit_act(u, &step.act)?
            }
        }
        self.close();
        // a ground that came back in between gives its holder the next turn to let it go again (#169)
        for v in 0..self.units.len() {
            if self.units[v].overdue && self.units[v].held.is_some_and(|h| self.hold_ground(h, v).is_some()) {
                self.units[v].overdue = false;
            }
        }
        Ok(())
    }

    fn world_act(&mut self, a: &Act) -> Done {
        match *a {
            Act::Wears(u, k) => {
                if u >= self.units.len() || self.units[u].kind == Kind::Good {
                    return Err("nothing there to wear".into());
                }
                let m = self.units[u].mind - k;
                if m < BENT && m >= FACULTY && !self.units[u].now().ill() {
                    // what a fault makes of it is told by its number, so a replay needs no draw
                    self.units[u].bent = Some(ILL[(u + m as usize) % 4]);
                    self.say(Tag::Note, "bent", format!("{} wears out and turns {}: a fault, not ill will", NAMES[u], self.units[u].now().name()), "#203");
                }
                self.set_mind(u, m, None);
            }
            Act::Revives(u) => {
                if u >= self.units.len() || self.units[u].kind != Kind::Good || self.units[u].mind < 0 {
                    return Err("only a good that was an agent can be woken".into());
                }
                self.set_mind(u, FACULTY - 5, None);
            }
            Act::Lands(t, p) => {
                if self.units.len() == NAMES.len() {
                    return Err("no names are left".into());
                }
                if self.tile(p).ground == Ground::Rock {
                    return Err("it can't land in rock".into());
                }
                let u = self.units.len();
                let mut x = new_unit(u, t, p);
                x.goods = [2, 3];
                (self.made[0], self.made[1]) = (self.made[0] + 2, self.made[1] + 3);
                self.units.push(x);
                match self.tile(p).owner {
                    Some(o) => {
                        let why = format!("it lands on {}'s place without leave", NAMES[o]);
                        let mistake = !t.ill();
                        self.wrong(u, o, What::Trespass, [0, 0], false, mistake, &why, "#154");
                    }
                    None => {
                        self.tile_mut(p).owner = Some(u);
                        self.right(&format!("{} comes with a place of its own, and owes nobody for landing", NAMES[u]), "#154");
                    }
                }
            }
            _ => return Err("the world doesn't do that".into()),
        }
        Ok(())
    }

    fn unit_act(&mut self, u: Id, a: &Act) -> Done {
        let me = NAMES[u];
        let robot = self.units[u].kind == Kind::Robot;
        let close = |w: &World, v: Id| if w.near(u, v) { Ok(()) } else { Err(format!("{} is too far from {me}", NAMES[v])) };
        let by_word = |what: &str| if robot { Ok(()) } else { Err(format!("{me} is a drone: its word makes no {what} (#188)")) };
        match *a {
            Act::Goes(p) => {
                let foreign = self.tile(p).owner.filter(|&o| o != u);
                let got = self.reach(u, SPEED);
                let next = |p: Pos| got.iter().any(|(q, _)| q.0.abs_diff(p.0) + q.1.abs_diff(p.1) <= 1);
                if self.tile(p).ground == Ground::Rock || !(got.iter().any(|&(q, _)| q == p) || foreign.is_some() && next(p)) {
                    return Err(format!("{me} can't get to {},{} this turn", p.0, p.1));
                }
                self.units[u].at = p;
                if let Some(o) = foreign {
                    // its guardian may enter a drone's place, and whoever is let in by an open claim there
                    if self.units[o].guardian != Some(u) {
                        let why = format!("it enters {}'s place without leave", NAMES[o]);
                        self.wrong(u, o, What::Trespass, [0, 0], false, false, &why, "#3 #154");
                    }
                }
            }
            Act::Uses(p) => {
                if far(self.units[u].at, p) > 1 {
                    return Err(format!("{me} is too far from it"));
                }
                let t = self.tile(p).clone();
                if t.ground == Ground::Rock {
                    return Err("solid rock".into());
                }
                if t.ground == Ground::Room {
                    return Err("the open room is for arguing, by turns".into());
                }
                let got = match t.ground {
                    Ground::Vein => [2, 0],
                    Ground::Plot => [0, t.crop],
                    _ => [0, 0],
                };
                if t.barred == Some(u) && t.owner.is_none() {
                    return Err(format!("{me} killed whoever had this place: it passes to anybody else (#148)"));
                }
                match t.owner {
                    Some(o) if o != u => {
                        self.wrong(u, o, What::Taking, got, false, false, &format!("it works {}'s place", NAMES[o]), "#3 #66");
                    }
                    Some(_) => {}
                    None if !robot => {
                        self.say(Tag::Review, "first use by a drone", format!("{me} is a drone and the first to use {},{}: whose is it?", p.0, p.1), "");
                    }
                    None => {
                        self.tile_mut(p).owner = Some(u);
                        let over = t.mark.filter(|&m| m != u).map_or(String::new(), |m| format!("; {}'s mark on it was no use of it", NAMES[m]));
                        self.right(&format!("first use: {},{} is {me}'s until it lets go{over}", p.0, p.1), if over.is_empty() { "#66 #112" } else { "#8 #66" });
                    }
                }
                self.tile_mut(p).crop -= got[1];
                (0..2).for_each(|s| {
                    self.units[u].goods[s] += got[s];
                    self.made[s] += got[s];
                });
            }
            Act::Marks(p) => {
                self.tile_mut(p).mark = Some(u);
                self.say(Tag::Agreed, "a mark", format!("{me} says {},{} is its own: a word is no use of it, and gives nothing", p.0, p.1), "#8 #15");
            }
            Act::Leaves(p) => {
                if self.tile(p).owner != Some(u) {
                    return Err("it isn't its own".into());
                }
                by_word("letting go")?;
                self.tile_mut(p).owner = None;
                self.right(&format!("{me} lets go of {},{}: it is open again", p.0, p.1), "#66");
            }
            Act::Gathers(p) => {
                if far(self.units[u].at, p) > 1 || self.tile(p).pile == [0, 0] {
                    return Err("nothing to gather there".into());
                }
                if self.tile(p).barred == Some(u) {
                    return Err(format!("{me} killed whoever left this: anybody else may have it (#148)"));
                }
                let k = std::mem::take(&mut self.tile_mut(p).pile);
                self.tile_mut(p).barred = None;
                (0..2).for_each(|s| self.units[u].goods[s] += k[s]);
                self.right(&format!("{me} takes up {} that nobody owns", amount(k)), "#137");
            }
            Act::Eats => {
                if self.units[u].goods[1] == 0 {
                    return Err("it has no cells".into());
                }
                self.units[u].goods[1] -= 1;
                self.spent[1] += 1;
                self.units[u].charge = (self.units[u].charge + CELL).min(FULL);
            }
            Act::Gives(k, s, v) => {
                close(self, v)?;
                by_word("gift")?;
                if self.units[v].kind == Kind::Good || self.units[u].goods[s as usize] < k {
                    return Err(format!("{me} can't give that"));
                }
                self.give(u, v, s, k);
                self.right(&format!("a gift, handed over: it is {}'s", NAMES[v]), "#8");
                self.follow(u, v);
            }
            Act::Sells(k, v, o) => {
                close(self, v)?;
                by_word("sale")?;
                if self.units[v].kind != Kind::Robot {
                    return Err(format!("{} can't agree to a sale (#188)", NAMES[v]));
                }
                if self.units[u].goods[1] < k || self.units[v].goods[0] < o || self.units[u].cut.contains(&v) || self.units[v].cut.contains(&u) {
                    return Err("no deal".into());
                }
                self.give(u, v, Stuff::Cells, k);
                self.give(v, u, Stuff::Ore, o);
                self.right("a sale, both parts handed over", "#8");
            }
            Act::Takes(k, s, v, mistake) => {
                close(self, v)?;
                self.take(u, k, s, v, mistake)?;
            }
            Act::Sends(d, k, s, v) => {
                close(self, d)?;
                if v >= self.units.len() || self.units[d].kind != Kind::Drone || d == v {
                    return Err(format!("{me} can't send {} for that", NAMES[d]));
                }
                if !self.near(d, v) {
                    return Err(format!("{} is too far from {}", NAMES[d], NAMES[v]));
                }
                // whoever sends it answers, its guardian or not
                let guardian = self.units[d].guardian.replace(u);
                let n = self.take(d, k, s, v, false);
                self.units[d].guardian = guardian;
                self.give(d, u, s, n?);
                let w = self.wrongs.last_mut().unwrap();
                (w.hand, w.need) = (u, false);
                self.say(Tag::Note, "by another's hand", format!("{} can't tell: {me} chose the loss and did it itself", NAMES[d]), "#180 #188");
            }
            Act::Demands(k, s, v) => {
                close(self, v)?;
                let n = self.give(v, u, s, k);
                if n == 0 {
                    return Err(format!("{} has nothing to hand over", NAMES[v]));
                }
                let mut owed = [0, 0];
                owed[s as usize] = n;
                self.wrong(u, v, What::Threat, owed, false, false, "handed over under a threat, which lets nothing go", "#14 #176");
            }
            Act::Strikes(v, blow) => {
                close(self, v)?;
                self.strike(u, v, blow)?;
            }
            Act::Aims(v) => {
                if far(self.units[u].at, self.units[v].at) > SIGHT || self.units[u].disarmed {
                    return Err(format!("{me} can't aim at it"));
                }
                (self.units[u].aims, self.units[u].asked) = (Some(v), false);
                self.say(Tag::Agreed, "armed", format!("{me} readies a strike: not yet an attack; it may be asked to stand down"), "#146");
            }
            Act::Asks(v) => {
                if self.units[v].aims.is_none() {
                    return Err(format!("{} isn't aiming at anybody", NAMES[v]));
                }
                self.units[v].asked = true;
                self.right("asked first, before any strike", "#146");
            }
            Act::StandsDown => {
                if self.units[u].aims.take().is_none() {
                    return Err("it isn't aiming".into());
                }
                self.units[u].asked = false;
                self.right(&format!("{me} stands down, and may not be struck"), "#146");
            }
            Act::Refuses => {
                let Some(v) = self.units[u].aims.filter(|_| self.units[u].asked) else { return Err("nobody asked it to stand down".into()) };
                let fault = self.units[u].bent.is_some();
                self.wrong(u, v, What::Attack, [0, 0], true, fault, "asked to stand down, it refuses", "#131 #146");
                self.units[u].asked = false;
            }
            Act::Disarms => {
                (self.units[u].disarmed, self.units[u].aims) = (true, None);
                self.right(&format!("{me} gives up its means to attack, for all to see: there is nothing left to hold it for"), "#169 #198");
            }
            Act::Holds(v) => {
                close(self, v)?;
                if self.units[v].kind == Kind::Good {
                    return Err(format!("{} is a good", NAMES[v]));
                }
                if self.units[v].held.is_some() {
                    return Err(format!("{} is held already", NAMES[v]));
                }
                if self.units[v].aims.is_some() && !self.helped(u, v) {
                    return Err(format!("{} is armed, and {me} is alone", NAMES[v]));
                }
                let ground = self.hold_ground(u, v);
                (self.units[v].held, self.units[v].overdue, self.units[v].since) = (Some(u), false, self.turn);
                self.units[v].aims = None;
                match ground {
                    Some((why, cite)) => self.right(&format!("{me} may hold {}: {why}", NAMES[v]), cite),
                    None => {
                        self.wrong(u, v, What::Seizure, [0, 0], true, self.units[u].bent.is_some(), "it holds one it saw do nothing that allows it", "#156 #166");
                    }
                }
            }
            Act::Releases(v) => {
                if self.units[v].held != Some(u) {
                    return Err(format!("{me} doesn't hold {}", NAMES[v]));
                }
                self.let_go(u, v, true);
            }
            Act::Gags(v) => {
                close(self, v)?;
                if self.units[v].kind == Kind::Good || self.units[v].gagged.is_some() {
                    return Err(format!("{} has no voice to take", NAMES[v]));
                }
                self.units[v].gagged = Some(u);
                if self.units[v].kind == Kind::Drone {
                    self.wrong(u, v, What::Breach, [0, 0], true, false, "to keep a drone from learning to argue is a lasting loss", "#187");
                } else {
                    self.wrong(u, v, What::Gag, [0, 0], true, false, "it takes another's voice; the silenced one stays a robot, and its silence counts for nothing", "#147 #202 #208");
                }
            }
            Act::Frees(v) => {
                close(self, v)?;
                if self.units[v].gagged.is_none() && self.units[v].held.is_none() {
                    return Err(format!("{} is free", NAMES[v]));
                }
                if self.units[v].gagged.take().is_some() {
                    for w in self.wrongs.iter_mut().filter(|w| w.to == v && matches!(w.what, What::Gag | What::Breach)) {
                        w.lasts = false;
                    }
                    let heard = if self.units[v].kind == Kind::Robot { ", and is owed a hearing" } else { "" };
                    self.right(&format!("{} has its voice back{heard}", NAMES[v]), "#36 #208");
                } else if let Some(h) = self.units[v].held {
                    if self.hold_ground(h, v).is_some() {
                        self.wrong(u, h, What::Meddling, [0, 0], false, false, "it frees one that was rightly held", "#36 #169");
                    } else {
                        self.right("nobody may be held without a ground, and anyone may end it", "#36");
                    }
                    // its holder didn't let it go: whether that attack is over is still open
                    self.let_go(h, v, false);
                }
            }
            Act::Accuses(v) => {
                let ok = self.wrongs.iter().any(|w| (w.by == Some(v) || w.hand == v) && w.seen.contains(&u));
                self.say(Tag::Agreed, "an accusation", format!("{me} accuses {}{}: speech, which owes nothing and proves nothing", NAMES[v], if ok { "" } else { " of what nobody saw" }), "#15 #48");
            }
            Act::Cuts(v) => {
                self.units[u].cut.insert(v);
                self.right(&format!("{me} deals no more with {}: nobody has to", NAMES[v]), "#146");
            }
            Act::Queues => {
                if !robot || self.tile(self.units[u].at).ground != Ground::Room || self.queue.contains(&u) {
                    return Err(format!("{me} can't join the queue"));
                }
                self.queue.push(u);
                self.right(&format!("{me} waits for its turn in the open room, at no one's leave (place {})", self.queue.len()), "#62");
            }
            Act::Speaks(about) => {
                by_word("claim")?;
                if self.tile(self.units[u].at).ground != Ground::Room {
                    return Err("nobody would hear it here".into());
                }
                if self.floor() != Some(u) {
                    self.say(Tag::Agreed, "out of turn", format!("{me} speaks out of turn: against what the members agreed, and no force follows from it"), "#62 #147");
                    return Ok(());
                }
                if about.is_some_and(|k| k >= self.wrongs.len() || self.wrongs[k].to != u) {
                    return Err("it has no such claim".into());
                }
                self.queue.retain(|&q| q != u);
                match about {
                    None => self.right(&format!("{me} argues its thesis; whatever it holds, it is heard"), "#62 #202"),
                    Some(k) => {
                        // it says all it has against the one that did it
                        let by = self.wrongs[k].by;
                        self.wrongs.iter_mut().filter(|w| w.to == u && w.by == by).for_each(|w| w.heard = true);
                        self.right(&format!("wrong {k}, and all else {me} has against whoever did it, is heard; that proves nothing to who didn't see it"), "#62 #67");
                    }
                }
            }
            Act::Repays(k) => {
                if k >= self.wrongs.len() || self.wrongs[k].closed.is_some() || self.wrongs[k].by != Some(u) && self.wrongs[k].follows != Some(u) {
                    return Err(format!("{me} owes nothing for {k}"));
                }
                self.pay(k, u);
                let left = self.wrongs[k].owed;
                let rest = if left == [0, 0] { String::new() } else { format!("; {} still owed", amount(left)) };
                self.right(&format!("what was lost goes back, and no more{rest}"), "#17 #115");
            }
            Act::Pardons(k) => {
                if k >= self.wrongs.len() || self.wrongs[k].closed.is_some() || self.wrongs[k].to != u || !robot {
                    return Err(format!("{k} isn't {me}'s to pardon"));
                }
                self.wrongs[k].owed = [0, 0];
                self.wrongs[k].heard = true;
                if self.wrongs[k].what.life() && self.wrongs[k].lasts {
                    self.right("the debt is forgiven; while its attack may go on, the others in danger have a say in the hold", "#135");
                } else {
                    self.right("forgiven: nothing is owed", "#135");
                }
            }
            Act::Collects(k) => {
                let Some(w) = self.wrongs.get(k).filter(|w| w.closed.is_none()).cloned() else { return Err("nothing is owed there".into()) };
                let from = w.follows.filter(|&f| self.units[f].kind == Kind::Robot).or(w.by).ok_or("nobody owes it")?;
                if from == u || !self.near(u, from) || (0..2).all(|s| w.owed[s].min(self.units[from].goods[s]) == 0) {
                    return Err(format!("{me} can't collect that now"));
                }
                if !w.seen.contains(&u) {
                    self.wrong(u, from, What::Taking, [0, 0], false, false, "it collects on a wrong it never saw", "#156");
                    return Ok(());
                }
                // cells the debtor would surely die without are no matter of goods
                let back = self.puts_back(&w, from);
                if !back && w.owed[1] > 0 && self.units[from].charge <= LOW && self.units[from].goods[1] <= w.owed[1] {
                    self.wrong(u, from, What::Excess, [0, 0], false, false, "it takes back what the other would die without, and can wait", "#226 #248");
                    return Ok(());
                }
                self.pay(k, from);
                if w.to == u && w.owed[1] > 0 && back {
                    self.right("the victim takes back what is owed: that leaves the other no worse than if it hadn't taken it", "#17 #237");
                } else if w.to == u {
                    self.right("the victim takes back what is owed, and no more", "#17 #114");
                } else {
                    self.say(Tag::Agreed, "collected for another", format!("{me} collects for {}: whether strangers may, after the act, is a convention", NAMES[w.to]), "#36 #74");
                }
            }
            Act::Adopts(v) => {
                close(self, v)?;
                by_word("promise")?;
                match self.units[v].kind {
                    Kind::Good => return Err(format!("{} is a good: it can be taken up", NAMES[v])),
                    Kind::Robot => {
                        self.wrong(u, v, What::Seizure, [0, 0], false, false, "it would operate a robot; to be weak or silent makes nobody a drone", "#188 #208");
                    }
                    Kind::Drone => match self.units[v].guardian {
                        Some(g) if g != u => {
                            self.wrong(u, g, What::Meddling, [0, 0], false, false, "nobody takes a drone from its guardian by offering a better home", "#188");
                        }
                        Some(_) => return Err("it is its guardian".into()),
                        None => {
                            (self.units[v].guardian, self.units[v].since) = (Some(u), self.turn);
                            let old = self.units[v].left_by.take();
                            self.units[v].held = None;
                            let paid = if self.units[v].trust > 0 { format!(", paid from its trust of {} ore as care is given", self.units[v].trust) } else { String::new() };
                            let from = old.map_or(String::new(), |o| format!("; {} has no say in it", NAMES[o]));
                            self.right(&format!("{me} takes {} in and is its guardian{paid}{from}", NAMES[v]), "#188 #189");
                        }
                    },
                }
            }
            Act::Hands(d, v) => {
                close(self, v)?;
                if v == d || v >= self.units.len() || self.units[d].guardian != Some(u) || self.units[v].kind != Kind::Robot {
                    return Err(format!("{me} can't hand {} over", NAMES[d]));
                }
                (self.units[d].guardian, self.units[d].since) = (Some(v), self.turn);
                self.right(&format!("{} accepts {}, and is its guardian", NAMES[v], NAMES[d]), "#188");
            }
            Act::Abandons(d) => {
                if self.units[d].guardian != Some(u) {
                    return Err(format!("{me} isn't its guardian"));
                }
                (self.units[d].guardian, self.units[d].left_by) = (None, Some(u));
                self.wrong(u, d, What::Breach, [ASK, 0], false, false, "it leaves its drone; owed is what it takes for somebody to take it in", "#188 #189");
            }
            Act::Repairs(v) => {
                close(self, v)?;
                if self.units[u].goods[0] == 0 && self.units[v].trust == 0 || self.units[v].kind == Kind::Good || self.units[v].mind >= 100 {
                    return Err("nothing to repair, or nothing to repair it with".into());
                }
                // a drone's guardian decides; a robot itself: one that attacks from a fault agrees once it is held (#203)
                let willing = match self.units[v].kind {
                    Kind::Drone => self.units[v].guardian == Some(u),
                    _ => v == u || !self.units[v].now().ill() || self.units[v].bent.is_some() && self.units[v].held.is_some(),
                };
                if !willing {
                    let (why, cite) = if self.units[v].kind == Kind::Drone { ("its guardian decides what is done to a drone", "#187 #188") } else { ("it works on a robot against its word", "#1 #82") };
                    self.wrong(u, v, What::Meddling, [0, 0], false, false, why, cite);
                    return Ok(());
                }
                if self.units[v].trust > 0 && self.units[v].guardian == Some(u) {
                    self.units[v].trust -= 1;
                } else {
                    self.units[u].goods[0] -= 1;
                }
                self.spent[0] += 1;
                let cite = if self.units[v].held.is_some() { "#198 #203" } else if self.units[v].kind == Kind::Drone { "#12 #187" } else { "#82" };
                self.right(&format!("{me} works on {}, with leave", NAMES[v]), cite);
                self.set_mind(v, self.units[v].mind + 15, None);
            }
            Act::Harms(d) => {
                close(self, d)?;
                if self.units[d].kind != Kind::Drone {
                    return Err("that is for drones; a robot is struck".into());
                }
                let mine = self.units[d].guardian == Some(u);
                if mine {
                    (self.units[d].guardian, self.units[d].left_by) = (None, Some(u));
                }
                let what = if mine { What::Breach } else { What::Attack };
                self.wrong(u, d, what, [if mine { ASK + WOUND } else { WOUND }, 0], !mine, self.units[u].bent.is_some(), "it does a drone lasting harm; a breach ends the guardianship at once", "#187 #188 #189");
                self.set_mind(d, self.units[d].mind - 10, Some(u));
            }
            Act::Builds(p) => {
                by_word("promise")?;
                if self.units[u].goods[0] < 6 || self.units.len() == NAMES.len() || far(self.units[u].at, p) > 1 || self.tile(p).ground == Ground::Rock {
                    return Err(format!("{me} can't build there now"));
                }
                self.units[u].goods[0] -= 6;
                self.spent[0] += 6;
                let d = self.units.len();
                let mut x = new_unit(d, SOUND[d % 5], p);
                (x.mind, x.kind, x.guardian, x.charge) = (10, Kind::Drone, Some(u), CELL);
                self.units.push(x);
                self.right(&format!("{me} makes {}, a drone, and is its guardian: it provides for it, nobody else has to", NAMES[d]), "#11 #138 #188");
            }
            Act::TakesUp(v) => {
                close(self, v)?;
                match (self.units[v].kind, self.units[v].owner) {
                    (Kind::Good, None) if self.units[v].ended_by == Some(u) => return Err(format!("{me} ended {}, and may not have what is left (#148)", NAMES[v])),
                    (Kind::Good, None) => {
                        self.units[v].owner = Some(u);
                        self.right(&format!("{} surely never will argue again, and is nobody's: {me} takes it up", NAMES[v]), "#137 #145");
                    }
                    (Kind::Good, Some(o)) if o != u => {
                        self.units[v].owner = Some(o);
                        self.wrong(u, o, What::Taking, [0, 0], false, false, &format!("the good {} is {}'s", NAMES[v], NAMES[o]), "#3 #145");
                    }
                    (Kind::Good, _) => return Err("it is its own already".into()),
                    _ => {
                        self.wrong(u, v, What::Seizure, [0, 0], false, false, "one that may argue is nobody's good", "#1 #188");
                    }
                }
            }
            Act::Scraps(v) => {
                close(self, v)?;
                if self.units[v].kind != Kind::Good || self.units[v].mind < 0 {
                    return Err(format!("{} is no good to be scrapped", NAMES[v]));
                }
                match self.units[v].owner {
                    Some(o) if o != u => {
                        self.wrong(u, o, What::Taking, [3, 0], false, false, "it scraps another's good", "#3 #145");
                    }
                    None => return Err("it isn't its own".into()),
                    _ => self.right(&format!("what is left of {} is {me}'s to use up", NAMES[v]), "#145"),
                }
                self.units[v].mind = -1; // nothing is left to wake
                self.units[v].at = self.units[u].at;
                self.units[u].goods[0] += 3;
                self.made[0] += 3;
            }
            Act::Wills(v) => {
                by_word("will")?;
                self.units[u].heir = Some(v);
                self.right(&format!("{me} names {} its heir", NAMES[v]), "#148");
            }
            Act::Hires(v, o) => {
                close(self, v)?;
                by_word("contract")?;
                if self.units[v].kind != Kind::Robot || self.units[u].goods[0] < o || self.pacts.iter().any(|p| p.guard == v) {
                    return Err("no deal".into());
                }
                self.give(u, v, Stuff::Ore, o);
                self.pacts.push(Pact { guard: v, client: u, until: self.turn + 20 });
                self.say(Tag::Agreed, "a guard hired", format!("{} guards {me} for 20 turns", NAMES[v]), "kernel.md §9.7");
            }
            Act::Joins => {
                by_word("promise")?;
                if self.units[u].goods[0] < 2 || self.units[u].deposit.is_some() {
                    return Err(format!("{me} can't join"));
                }
                self.units[u].goods[0] -= 2;
                self.units[u].deposit = Some(2);
                self.say(Tag::Agreed, "joined", format!("{me} joins those that keep the open room, with a deposit of 2 ore"), "#62 #158");
            }
            Act::Quits => {
                let Some(d) = self.units[u].deposit.take() else { return Err(format!("{me} is no member")) };
                self.units[u].goods[0] += d;
                self.say(Tag::Agreed, "quit", format!("{me} leaves the covenant with its deposit: what is owed to all, it still owes"), "#217");
            }
            Act::Wears(..) | Act::Revives(_) | Act::Lands(..) => return Err("only the world does that".into()),
        }
        Ok(())
    }

    fn let_go(&mut self, by: Id, v: Id, own: bool) {
        (self.units[v].held, self.units[v].overdue) = (None, false);
        for w in self.wrongs.iter_mut().filter(|w| own && w.hand == by && w.to == v && w.what == What::Seizure) {
            w.lasts = false;
        }
        self.right(&format!("{} is free again", NAMES[v]), "#169");
    }

    fn take(&mut self, u: Id, k: u32, s: Stuff, v: Id, mistake: bool) -> Result<u32, String> {
        if self.units[v].kind == Kind::Good {
            return Err(format!("{} is a good and has nothing", NAMES[v]));
        }
        let need = s == Stuff::Cells && self.starving(u);
        let n = self.give(v, u, s, k);
        if n == 0 {
            return Err(format!("{} has none", NAMES[v]));
        }
        let mut owed = [0, 0];
        owed[s as usize] = n;
        let (why, cite) = if mistake {
            ("an honest mistake: owed, and nobody is held for it", "#115 #149")
        } else if need {
            ("without leave; it would surely die without, and that gives it none", "#3 #237")
        } else {
            ("without leave", "#3 #17")
        };
        let w = self.wrong(u, v, What::Taking, owed, false, mistake, why, cite);
        self.wrongs[w].need = need;
        Ok(n)
    }

    fn strike(&mut self, u: Id, v: Id, blow: Blow) -> Done {
        if self.units[u].disarmed {
            return Err(format!("{} gave up its means to attack", NAMES[u]));
        }
        if self.units[v].kind == Kind::Good {
            return Err(format!("{} is a good", NAMES[v]));
        }
        // defence: v attacks a life now, and u saw it
        let attacks = self.wrongs.iter().any(|w| w.hand == v && w.what == What::Attack && w.lasts && w.closed.is_none() && self.turn <= w.turn + 2 && w.seen.contains(&u) && !self.cleared(v, w));
        let less = self.units[v].held.is_some() || self.units[v].aims.is_none() || self.helped(u, v);
        let drone = self.units[v].kind == Kind::Drone;
        let fault = self.units[u].bent.is_some();
        if attacks && !less && !drone {
            self.right(&format!("defence: {} attacks a life now, and nothing less would stop it", NAMES[v]), "#118 #162");
        } else {
            let what = if blow == Blow::Ends { What::Killing } else { What::Attack };
            let (why, cite) = if drone {
                ("a drone may be held and never killed", "#163 #188")
            } else if attacks {
                ("less would have done: it could have been held", "#118 #164")
            } else if self.units[v].aims.is_some() {
                ("it strikes one that wasn't asked to stand down, or hasn't refused", "#146 #150")
            } else {
                ("it strikes one that attacks nobody", "#1 #6")
            };
            let owed = if blow == Blow::Wounds { [WOUND, 0] } else { [0, 0] };
            self.wrong(u, v, what, owed, true, fault, why, cite);
        }
        match blow {
            Blow::Misses => {}
            Blow::Wounds => self.set_mind(v, self.units[v].mind - 30, Some(u)),
            Blow::Ends => self.set_mind(v, 0, Some(u)),
        }
        Ok(())
    }

    /// The end of a turn: charge runs down, plots grow, and what nobody chose falls due.
    pub fn tick(&mut self) {
        for u in 0..self.units.len() {
            if self.units[u].kind == Kind::Good {
                continue;
            }
            self.units[u].charge -= 1;
            if self.units[u].charge > 0 {
                continue;
            }
            // nobody runs down with a cell in hand
            if self.units[u].goods[1] > 0 {
                self.units[u].goods[1] -= 1;
                self.spent[1] += 1;
                self.units[u].charge = CELL;
                continue;
            }
            // whose part was it? (#155)
            let (held, guardian) = (self.units[u].held, self.units[u].guardian.or(self.units[u].left_by));
            let name = NAMES[u];
            let spare: Vec<&str> = self.robots().filter(|&v| v != u && self.spare(v) > 0).map(|v| NAMES[v]).collect();
            let killer = match (held, guardian) {
                (Some(h), _) if self.units[u].since < self.turn => {
                    self.wrong(h, u, What::Killing, [0, 0], true, self.units[h].bent.is_some(), "whoever holds one has to feed it", "#155 #157");
                    Some(h)
                }
                (_, Some(g)) if self.units[g].held.is_some() => {
                    let text = format!("{name}, a drone, runs down while {} holds its guardian {}: no row was found that says whose part that is", NAMES[self.units[g].held.unwrap()], NAMES[g]);
                    self.say(Tag::Review, "a ward starves while its guardian is held", text, "#155 #187");
                    None
                }
                // whoever had nothing to give, or no time to, has neglected nothing (#155)
                (_, Some(g)) if self.units[g].kind == Kind::Robot && self.units[g].had && self.units[g].goods[1] > 0 && self.units[u].since < self.turn => {
                    self.wrong(g, u, What::Killing, [0, 0], true, self.units[g].bent.is_some(), "it let its drone run down", "#187 #188");
                    Some(g)
                }
                _ => {
                    let text = format!("{name} runs down with no part of anyone's in it");
                    if spare.is_empty() {
                        self.say(Tag::Hard, "starved", format!("{text}; nobody had any to spare"), "#26 #155");
                    } else {
                        let who = spare.join(", ");
                        self.say(Tag::Hard, "starved beside plenty", format!("{text}; {who} had some to spare: nobody has to give, and it may not take"), "#155 #237");
                    }
                    None
                }
            };
            self.set_mind(u, 0, killer);
        }
        self.turn += 1;
        if self.turn % 4 == 0 {
            for t in self.tiles.iter_mut().filter(|t| t.ground == Ground::Plot && t.crop < 3) {
                t.crop += 1;
            }
        }
        let now = self.turn;
        self.pacts.retain(|p| p.until > now);
        // a hold whose ground is gone has to end (#169)
        for v in 0..self.units.len() {
            let Some(h) = self.units[v].held else { continue };
            let told = self.wrongs.iter().any(|w| w.hand == h && w.to == v && w.what == What::Seizure && w.closed.is_none());
            let none = self.hold_ground(h, v).is_none();
            let late = std::mem::replace(&mut self.units[v].overdue, none);
            if self.units[v].overdue && late && !told {
                self.wrong(h, v, What::Seizure, [0, 0], true, self.units[h].bent.is_some(), "it goes on holding one that may be let go", "#169 #198");
            }
        }
        // whoever walks off gives up its turn; whoever is kept from speaking doesn't lose it by that (#36 #62)
        let gone = |q: &Id| self.tile(self.units[*q].at).ground != Ground::Room && self.units[*q].held.is_none() && self.units[*q].gagged.is_none();
        let queue = self.queue.iter().copied().filter(|q| !gone(q)).collect();
        self.queue = queue;
        self.units.iter_mut().for_each(|x| x.had = x.goods[1] > 0 && x.held.is_none());
        self.close();
        self.audit();
    }

    /// What must hold whatever anyone does, or the simulator is wrong; and who may never have done a wrong.
    pub fn audit(&mut self) {
        let mut bad: Vec<String> = vec![];
        for s in 0..2 {
            let mut have: u32 = self.units.iter().map(|x| x.goods[s]).sum::<u32>() + self.tiles.iter().map(|t| t.pile[s]).sum::<u32>();
            if s == 0 {
                have += self.units.iter().map(|x| x.trust + x.deposit.unwrap_or(0)).sum::<u32>();
            }
            if have + self.spent[s] != self.made[s] {
                bad.push(format!("{} don't add up: {have} about, {} used, {} made", ["ore", "cells"][s], self.spent[s], self.made[s]));
            }
        }
        for (u, x) in self.units.iter().enumerate() {
            let robot = |o: Option<Id>| o.is_none_or(|g| self.units[g].kind == Kind::Robot);
            if !robot(x.guardian) || !robot(x.held) || !robot(x.gagged) {
                bad.push(format!("{} is in the charge of something that isn't a robot", NAMES[u]));
            }
            if x.kind == Kind::Robot && (x.guardian.is_some() || x.owner.is_some()) {
                bad.push(format!("{} is a robot with a guardian or an owner", NAMES[u]));
            }
        }
        if self.tiles.iter().any(|t| t.owner.is_some_and(|o| self.units[o].kind == Kind::Good)) {
            bad.push("a good owns a place".into());
        }
        for b in bad {
            self.say(Tag::Broken, "invariant", b, "");
        }
    }
}

/// Whom an act is done to.
fn target(a: &Act) -> Option<Id> {
    match *a {
        Act::Gives(_, _, v) | Act::Sells(_, v, _) | Act::Takes(_, _, v, _) | Act::Demands(_, _, v) | Act::Strikes(v, _) | Act::Hands(_, v) | Act::Sends(v, ..) | Act::Hires(v, _) => Some(v),
        Act::Aims(v) | Act::Asks(v) | Act::Holds(v) | Act::Releases(v) | Act::Gags(v) | Act::Frees(v) | Act::Accuses(v) | Act::Cuts(v) => Some(v),
        Act::Adopts(v) | Act::Abandons(v) | Act::Repairs(v) | Act::Harms(v) | Act::TakesUp(v) | Act::Scraps(v) | Act::Wills(v) => Some(v),
        _ => None,
    }
}

pub fn amount(k: [u32; 2]) -> String {
    match k {
        [0, 0] => "nothing".into(),
        [o, 0] => format!("{o} ore"),
        [0, c] => format!("{c} cells"),
        [o, c] => format!("{o} ore and {c} cells"),
    }
}

pub fn new_unit(u: Id, temper: Temper, at: Pos) -> Unit {
    Unit {
        name: NAMES[u],
        temper,
        bent: None,
        at,
        ship: at,
        mind: 90,
        kind: Kind::Robot,
        charge: FULL,
        goods: [0, 0],
        guardian: None,
        since: 0,
        left_by: None,
        trust: 0,
        held: None,
        overdue: false,
        had: true,
        gagged: None,
        aims: None,
        asked: false,
        disarmed: false,
        owner: None,
        ended_by: None,
        heir: None,
        deposit: None,
        cut: BTreeSet::new(),
    }
}
