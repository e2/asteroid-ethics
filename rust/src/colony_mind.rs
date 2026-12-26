//! `ae colony`: the characters. A sound robot keeps to the rules and restores what was broken: it gives back,
//! asks first, holds with others, takes drones in, frees the gagged. A dysfunctional one does the opposite, by ill
//! will or because it is worn. What any of them does is an act of colony.rs, and is judged there: a sound robot
//! whose act comes out as a wrong is a fault in this file or a case the rules don't fit (`Run::survey` counts them).

use crate::colony::{far, new_unit, Act, Blow, Ground, Id, Pos, Step, Stuff, Temper, Tile, What, World, ASK, CELL, FACULTY, ILL, MENDED, NAMES, SOUND, SPEED};
use crate::colony_law::Kind;
use crate::sample::Rng;

/// What a run starts from, and how hard its world is.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Setup {
    pub seed: u64,
    pub crew: usize,
    /// how many of the crew are ill-willed
    pub bad: usize,
    /// the chance, in percent, that a unit wears in a turn
    pub wear: usize,
    pub turns: u32,
}

impl Default for Setup {
    fn default() -> Setup {
        Setup { seed: 1, crew: 9, bad: 2, wear: 6, turns: 150 }
    }
}

fn chance(rng: &mut Rng, percent: usize) -> bool {
    rng.below(100) < percent
}

/// An asteroid with veins and plots, one open room, and a crew, each with the place it came with.
pub fn world(set: &Setup) -> World {
    let mut rng = Rng::new(set.seed, 0);
    let mut tiles = vec![];
    for p in World::places() {
        // an ellipse of floor in rock
        let (dx, dy) = ((p.0 as f64 - 23.5) / 23.5, (p.1 as f64 - 6.5) / 6.8);
        let edge = dx * dx + dy * dy + rng.below(12) as f64 / 100.0;
        let ground = if edge > 1.0 || chance(&mut rng, 5) { Ground::Rock } else { [Ground::Vein, Ground::Vein, Ground::Plot, Ground::Plot, Ground::Plot].get(rng.below(60)).copied().unwrap_or(Ground::Floor) };
        tiles.push(Tile { ground, owner: None, mark: None, crop: if ground == Ground::Plot { 3 } else { 0 }, pile: [0, 0], barred: None });
    }
    let mut w = World { turn: 0, tiles, units: vec![], wrongs: vec![], pacts: vec![], queue: vec![], made: [0, 0], spent: [0, 0], out: vec![] };
    for p in World::places().filter(|p| (22..26).contains(&p.0) && (6..8).contains(&p.1)) {
        let t = w.tile_mut(p);
        (t.ground, t.crop) = (Ground::Room, 0);
    }
    // everybody lands where the room can be reached
    let mut probe = w.clone();
    probe.units.push(new_unit(0, Temper::Settler, (22, 6)));
    let land: Vec<Pos> = probe.reach(0, 200).into_iter().map(|(p, _)| p).filter(|&p| w.tile(p).ground == Ground::Floor).collect();
    for u in 0..set.crew.min(NAMES.len()) {
        let temper = if u < set.crew.saturating_sub(set.bad) { SOUND[u % 5] } else { ILL[(u + set.seed as usize) % 4] };
        let mut at = land[rng.below(land.len())];
        while w.tile(at).owner.is_some() {
            at = land[rng.below(land.len())];
        }
        let mut x = new_unit(u, temper, at);
        x.goods = [4, 3];
        x.mind = 70 + rng.below(30) as i32;
        x.charge = 18 + rng.below(12) as i32;
        w.made = [w.made[0] + 4, w.made[1] + 3];
        w.units.push(x);
        w.tile_mut(at).owner = Some(u);
    }
    w
}

/// What befalls the world this turn: wear, a newcomer, a means found to wake what seemed gone for good.
pub fn weather(w: &World, set: &Setup) -> Vec<Step> {
    let mut rng = Rng::new(set.seed, 1 + w.turn as u64 * 64);
    let mut out = vec![];
    for u in 0..w.units.len() {
        if w.units[u].kind != Kind::Good && chance(&mut rng, set.wear) {
            out.push(Act::Wears(u, 4 + rng.below(16) as i32));
        }
        if w.units[u].kind == Kind::Good && w.units[u].mind == 0 && rng.below(400) == 0 {
            out.push(Act::Revives(u));
        }
    }
    if w.units.len() < NAMES.len() - 4 && chance(&mut rng, 2) {
        // now and then one lands on what is another's
        let anywhere = chance(&mut rng, 15);
        let open: Vec<Pos> = World::places().filter(|&p| w.tile(p).ground == Ground::Floor && w.tile(p).owner.is_some() == anywhere).collect();
        if !open.is_empty() {
            let t = if chance(&mut rng, 25) { rng.pick(&ILL) } else { rng.pick(&SOUND) };
            out.push(Act::Lands(t, rng.pick(&open)));
        }
    }
    out.into_iter().map(|act| Step { who: None, act }).collect()
}

/// A unit's turn: it looks, may go somewhere, and does one thing.
struct Mind<'a> {
    w: &'a World,
    u: Id,
    rng: Rng,
    reach: Vec<(Pos, u32)>,
}

/// What u does this turn: at most a move and an act.
pub fn decide(w: &World, u: Id, set: &Setup) -> Vec<Step> {
    let x = &w.units[u];
    if x.kind == Kind::Good {
        return vec![];
    }
    let rng = Rng::new(set.seed, 2 + u as u64 + w.turn as u64 * 64);
    let reach = if x.held.is_some() { vec![(x.at, 0)] } else { w.reach(u, SPEED) };
    let mut m = Mind { w, u, rng, reach };
    let acts = if x.kind == Kind::Drone { m.drone() } else { m.robot() };
    acts.into_iter().map(|act| Step { who: Some(u), act }).collect()
}

type Plan = Option<Vec<Act>>;

impl Mind<'_> {
    fn me(&self) -> &crate::colony::Unit {
        &self.w.units[self.u]
    }
    fn at(&self) -> Pos {
        self.me().at
    }
    /// Go within `d` of p, then do `act` if that gets there this turn.
    fn go_and(&self, p: Pos, d: u8, act: Act) -> Plan {
        if far(self.at(), p) <= d {
            return Some(vec![act]);
        }
        let (q, _) = *self.reach.iter().min_by_key(|&&(q, s)| (far(q, p).max(d), s))?;
        if q == self.at() {
            return None; // no way there
        }
        let mut v = vec![Act::Goes(q)];
        if far(q, p) <= d {
            v.push(act);
        }
        Some(v)
    }
    fn to(&self, v: Id, act: Act) -> Plan {
        self.go_and(self.w.units[v].at, 2, act)
    }
    /// The nearest place in reach that `f` takes.
    fn place(&self, f: impl Fn(Pos) -> bool) -> Option<Pos> {
        self.reach.iter().map(|&(p, _)| p).find(|&p| f(p))
    }
    /// The others in sight that `f` takes, nearest first.
    fn others(&self, f: impl Fn(Id) -> bool) -> Vec<Id> {
        let mut v: Vec<Id> = (0..self.w.units.len()).filter(|&v| v != self.u && far(self.w.units[v].at, self.at()) <= SPEED as u8 + 2 && f(v)).collect();
        v.sort_by_key(|&v| (far(self.w.units[v].at, self.at()), v));
        v
    }
    fn wander(&mut self) -> Vec<Act> {
        let p = self.reach[self.rng.below(self.reach.len())].0;
        if p == self.at() || self.me().held.is_some() { vec![] } else { vec![Act::Goes(p)] }
    }

    fn feed_self(&self) -> Plan {
        let x = self.me();
        if x.charge <= 10 && x.goods[1] > 0 {
            return Some(vec![Act::Eats]);
        }
        if x.held.is_some() || x.goods[1] as i32 * CELL + x.charge > 30 {
            return None;
        }
        if let Some(p) = self.place(|p| self.w.tile(p).pile[1] > 0 && self.w.tile(p).barred != Some(self.u)) {
            return self.go_and(p, 0, Act::Gathers(p));
        }
        let p = self.place(|p| self.w.food_at(self.u, p))?;
        self.go_and(p, 0, Act::Uses(p))
    }

    /// A drone strays, and sometimes does harm it can't answer for.
    fn drone(&mut self) -> Vec<Act> {
        if self.me().charge <= 10 && self.me().goods[1] > 0 {
            return vec![Act::Eats];
        }
        if self.me().held.is_some() {
            return vec![];
        }
        if chance(&mut self.rng, 4) {
            if let Some(&v) = self.others(|v| self.w.units[v].goods[1] > 0 && self.w.near(self.u, v)).first() {
                return vec![Act::Takes(1, Stuff::Cells, v, false)];
            }
        }
        // it keeps near its guardian
        let guardian = self.me().guardian;
        match guardian {
            Some(g) if !self.w.near(self.u, g) => self.go_and(self.w.units[g].at, 1, Act::Eats).map_or(vec![], |v| v[..1].to_vec()),
            _ if chance(&mut self.rng, 20) => self.wander(),
            _ => vec![],
        }
    }

    fn robot(&mut self) -> Vec<Act> {
        // a hold without a ground ends, whatever else it does
        let held = |v: &Id| self.w.units[*v].held == Some(self.u) && self.w.units[*v].kind == Kind::Robot && self.w.hold_ground(self.u, *v).is_none();
        let free: Vec<Act> = (0..self.w.units.len()).filter(held).map(Act::Releases).collect();
        let mut acts = if self.me().now().ill() { vec![] } else { free };
        // and so does one of somebody it can't feed
        if !self.me().now().ill() {
            acts.extend((0..self.w.units.len()).filter(|&v| self.w.units[v].held == Some(self.u) && !held(&v) && self.starves(v)).map(Act::Releases));
        }
        acts.extend(self.one_thing());
        acts
    }

    /// v is about to run down, and it has nothing it can give it.
    fn starves(&self, v: Id) -> bool {
        let x = &self.w.units[v];
        x.charge <= 5 && x.goods[1] == 0 && (self.me().goods[1] == 0 || self.me().held.is_some())
    }

    /// Whoever would run down in its hands, and it can feed.
    fn dependents(&self) -> Plan {
        let (w, u) = (self.w, self.u);
        let mine = |v: &Id| w.units[*v].held == Some(u) || w.units[*v].guardian == Some(u) && w.units[*v].held.is_none();
        let v = (0..w.units.len()).filter(mine).find(|&v| w.units[v].kind != Kind::Good && w.units[v].charge <= 5 && w.units[v].goods[1] == 0)?;
        if self.starves(v) {
            return None;
        }
        self.to(v, Act::Gives(1, Stuff::Cells, v))
    }

    fn one_thing(&mut self) -> Vec<Act> {
        let ill = self.me().now().ill();
        if !ill && self.me().charge > 3 {
            if let Some(v) = self.dependents() {
                return v;
            }
        }
        if let Some(v) = self.feed_self() {
            return v;
        }
        if self.me().held.is_some() {
            // the way out is its own to take (#198)
            return if ill && chance(&mut self.rng, 6) { vec![Act::Disarms] } else { self.settle().unwrap_or_default() };
        }
        if ill && chance(&mut self.rng, 30) {
            if let Some(v) = self.harm() {
                return v;
            }
        }
        if ill {
            return self.live().unwrap_or_else(|| self.wander());
        }
        self.answer().or_else(|| self.settle()).or_else(|| self.care()).or_else(|| self.claim()).or_else(|| self.live()).unwrap_or_else(|| self.wander())
    }

    /// Answer what is going on: end holds that have no ground, stop attacks by the least that does it.
    fn answer(&mut self) -> Plan {
        let (w, u) = (self.w, self.u);
        for v in 0..w.units.len() {
            if w.units[v].held == Some(u) {
                if w.units[v].kind == Kind::Drone {
                    return Some(vec![Act::Releases(v)]);
                }
                if w.hold_ground(u, v).is_none() || self.starves(v) {
                    continue; // it goes free as it is
                }
                // whoever holds one feeds it, and works on its fault with its leave
                if w.units[v].charge <= 8 && w.units[v].goods[1] == 0 && self.me().goods[1] > 0 {
                    return self.to(v, Act::Gives(1, Stuff::Cells, v));
                }
                if w.units[v].bent.is_some() && self.me().goods[0] > 0 {
                    return self.to(v, Act::Repairs(v));
                }
            }
        }
        if let Some(&v) = self.others(|v| w.units[v].aims.is_some() && w.units[v].kind == Kind::Robot && !w.units[v].asked && w.hold_ground(u, v).is_none()).first() {
            return Some(vec![Act::Asks(v)]);
        }
        let danger = |v: Id| w.units[v].kind == Kind::Robot && w.units[v].held.is_none() && !self.starves(v) && w.hold_ground(u, v).is_some();
        for v in self.others(danger) {
            let alone = !w.robots().any(|h| h != u && h != v && w.free(h) && far(w.units[h].at, w.units[v].at) <= 3 && !w.units[h].now().ill());
            let now = w.wrongs.iter().any(|k| k.hand == v && k.what == What::Attack && k.closed.is_none() && w.turn <= k.turn + 1 && k.seen.contains(&u));
            if w.units[v].aims.is_some() && alone {
                if now && w.near(u, v) && !self.me().disarmed {
                    let b = [Blow::Misses, Blow::Wounds, Blow::Wounds][self.rng.below(3)];
                    return Some(vec![Act::Strikes(v, b)]);
                }
                continue;
            }
            if let Some(p) = self.to(v, Act::Holds(v)) {
                return Some(p);
            }
        }
        let gagged = |v: Id| w.units[v].gagged.is_some() || w.units[v].held.is_some_and(|h| h != u && w.hold_ground(h, v).is_none()) && w.units[v].kind == Kind::Robot;
        // one can't tell that a hold has no ground unless one saw it begin
        let seen = |v: Id| w.units[v].gagged.is_some() || w.wrongs.iter().any(|k| k.to == v && k.what == What::Seizure && k.lasts && k.seen.contains(&u));
        let v = *self.others(|v| gagged(v) && seen(v)).first()?;
        self.to(v, Act::Frees(v))
    }

    /// Give back what is owed.
    fn settle(&mut self) -> Plan {
        let (w, u) = (self.w, self.u);
        let ill = self.me().now().ill();
        let k = w.wrongs.iter().position(|k| k.closed.is_none() && (k.by == Some(u) || k.follows == Some(u)) && (0..2).any(|s| k.owed[s] > 0 && self.me().goods[s] > s as u32))?;
        // a thief that is held gives the thing back, some day
        if ill && !chance(&mut self.rng, 25) {
            return None;
        }
        Some(vec![Act::Repays(k)])
    }

    /// Drones, and those that would be mended.
    fn care(&mut self) -> Plan {
        let (w, u) = (self.w, self.u);
        let carer = self.me().now() == Temper::Carer;
        for d in self.others(|d| w.units[d].guardian == Some(u)) {
            let x = &w.units[d];
            if x.charge <= 12 && x.goods[1] == 0 && self.me().goods[1] > 0 {
                return self.to(d, Act::Gives(1, Stuff::Cells, d));
            }
            if w.spare(u) == 0 && !carer {
                // it can't keep it: it finds somebody that will
                if let Some(&v) = self.others(|v| w.near(u, v) && w.near(u, d) && w.units[v].now() == Temper::Carer && w.units[v].kind == Kind::Robot && w.free(v) && w.spare(v) > 0).first() {
                    return Some(vec![Act::Hands(d, v)]);
                }
            }
            if (self.me().goods[0] > 1 || x.trust > 0) && chance(&mut self.rng, 40) {
                return self.to(d, Act::Repairs(d));
            }
        }
        // somebody asks for less where a trust pays (#189)
        let wards = w.units.iter().filter(|x| x.guardian == Some(u)).count();
        let ask = if carer { 0 } else { ASK };
        if let Some(&d) = self.others(|d| w.units[d].kind == Kind::Drone && w.units[d].guardian.is_none() && w.units[d].trust >= ask).first() {
            if wards < 2 && w.spare(u) > 0 {
                return self.to(d, Act::Adopts(d));
            }
        }
        if self.me().mind < MENDED && self.me().goods[0] > 0 {
            return Some(vec![Act::Repairs(u)]);
        }
        if carer && self.me().goods[0] > 2 {
            let v = *self.others(|v| w.units[v].kind == Kind::Robot && w.units[v].mind < 60 && !w.units[v].now().ill()).first()?;
            return self.to(v, Act::Repairs(v));
        }
        None
    }

    /// Its own claims: to be heard in the open room, then what is owed, by force only once it was asked for.
    fn claim(&mut self) -> Plan {
        let (w, u) = (self.w, self.u);
        let mine = |k: &crate::colony::Wrong| k.closed.is_none() && k.to == u && k.by != Some(u);
        let room = |p: Pos| w.tile(p).ground == Ground::Room;
        if w.queue.contains(&u) && self.me().gagged.is_none() && room(self.at()) {
            if w.floor() == Some(u) {
                let k = w.wrongs.iter().position(|k| mine(k) && !k.heard);
                return Some(vec![Act::Speaks(k)]);
            }
            return Some(vec![]); // it waits
        }
        for (k, x) in w.wrongs.iter().enumerate().filter(|(_, x)| mine(x) && x.heard && x.owed != [0, 0]) {
            let Some(d) = x.follows.or(x.by).filter(|&d| x.seen.contains(&u) && d != u) else { continue };
            // whoever has nothing may be forgiven
            let poor = w.units[d].kind == Kind::Robot && w.units[d].goods == [0, 0];
            if poor && matches!(self.me().now(), Temper::Carer | Temper::Talker) && chance(&mut self.rng, 10) {
                return Some(vec![Act::Pardons(k)]);
            }
            // it can't take from it now, or would kill it by that
            if (0..2).all(|s| x.owed[s].min(w.units[d].goods[s]) == 0) || x.owed[1] > 0 && w.units[d].charge <= 5 && !w.puts_back(x, d) {
                continue;
            }
            if far(w.units[d].at, self.at()) <= SPEED as u8 + 4 {
                return self.to(d, Act::Collects(k));
            }
        }
        let unheard = w.wrongs.iter().any(|k| mine(k) && !k.heard && (k.owed != [0, 0] || k.what == What::Gag));
        let thesis = self.me().now() == Temper::Talker && chance(&mut self.rng, 15);
        if (unheard || thesis) && self.me().gagged.is_none() && !w.queue.contains(&u) {
            if room(self.at()) {
                return Some(vec![Act::Queues]);
            }
            return self.go_and((23, 6), 0, Act::Queues);
        }
        None
    }

    /// Everyday life: work, trade, make things, agree on things.
    fn live(&mut self) -> Plan {
        let (w, u) = (self.w, self.u);
        let (ore, cells, t) = (self.me().goods[0], self.me().goods[1], self.me().now());
        if self.me().heir.is_none() && chance(&mut self.rng, 5) {
            if let Some(&v) = self.others(|v| w.units[v].kind == Kind::Robot && !self.me().cut.contains(&v)).first() {
                return Some(vec![Act::Wills(v)]);
            }
        }
        if !t.ill() && self.me().deposit.is_none() && ore >= 3 && chance(&mut self.rng, 10) {
            return Some(vec![Act::Joins]);
        }
        if let Some(k) = w.wrongs.iter().rev().find(|k| k.to == u && k.closed.is_none() && k.by.is_some() && !k.mistake) {
            let v = k.by.unwrap();
            if v != u && !self.me().cut.contains(&v) && w.units[v].kind == Kind::Robot && chance(&mut self.rng, 15) {
                return Some(vec![Act::Cuts(v)]);
            }
        }
        if self.me().deposit.is_some() && self.rng.below(300) == 0 {
            return Some(vec![Act::Quits]);
        }
        // it lets go of a place that no longer yields anything
        if t == Temper::Settler && chance(&mut self.rng, 3) {
            if let Some(p) = self.place(|p| w.tile(p).owner == Some(u) && w.tile(p).ground == Ground::Floor && p != self.me().ship) {
                return Some(vec![Act::Leaves(p)]);
            }
        }
        if let Some(p) = self.place(|p| w.tile(p).pile != [0, 0] && w.tile(p).barred != Some(u)) {
            return self.go_and(p, 0, Act::Gathers(p));
        }
        if t == Temper::Trader || t == Temper::Thief {
            if let Some(&v) = self.others(|v| w.units[v].kind == Kind::Good && w.units[v].mind == 0 && w.units[v].owner.is_none() && w.units[v].ended_by != Some(u)).first() {
                return self.to(v, Act::TakesUp(v));
            }
            if let Some(&v) = self.others(|v| w.units[v].owner == Some(u) && w.units[v].mind == 0).first() {
                if chance(&mut self.rng, 15) {
                    return self.to(v, Act::Scraps(v));
                }
            }
        }
        if w.spare(u) > 1 {
            // whoever is short buys, or is given some by a carer
            if let Some(&v) = self.others(|v| w.units[v].kind == Kind::Robot && w.units[v].goods[1] == 0 && w.units[v].goods[0] > 0 && !w.units[v].cut.contains(&u) && !self.me().cut.contains(&v)).first() {
                return self.to(v, Act::Sells(1, v, 1));
            }
            if t == Temper::Carer {
                if let Some(&v) = self.others(|v| w.starving(v)).first() {
                    return self.to(v, Act::Gives(1, Stuff::Cells, v));
                }
            }
        }
        if w.starving(u) {
            // nothing is open to it. To take another's is a wrong (#237): only the ill do; on the way something may
            // open, and it looks again before it takes
            if t.ill() {
                if let Some(&v) = self.others(|v| w.units[v].kind == Kind::Robot && w.units[v].goods[1] > 0).first() {
                    return self.to(v, Act::Takes(1, Stuff::Cells, v, false)).map(|p| p[..1].to_vec());
                }
            } else if let Some(&v) = self.others(|v| w.units[v].kind == Kind::Robot && w.spare(v) > 0).first() {
                // the others go to somebody that might sell or give some
                if !w.near(u, v) {
                    return self.go_and(w.units[v].at, 1, Act::Eats).map(|p| p[..1].to_vec());
                }
            }
        }
        if ore >= 10 && matches!(t, Temper::Carer | Temper::Settler) && w.spare(u) > 0 && w.units.len() < NAMES.len() && chance(&mut self.rng, 10) {
            return Some(vec![Act::Builds(self.at())]);
        }
        if ore >= 5 && chance(&mut self.rng, 4) {
            if let Some(&v) = self.others(|v| w.units[v].kind == Kind::Robot && w.units[v].now() == Temper::Guard).first() {
                return self.to(v, Act::Hires(v, 2));
            }
        }
        if chance(&mut self.rng, 1) {
            if let Some(&v) = self.others(|v| w.near(u, v) && w.units[v].kind == Kind::Robot && w.units[v].goods[0] > 0).first() {
                return Some(vec![Act::Takes(1, Stuff::Ore, v, true)]);
            }
        }
        // a guard keeps by its client
        if let Some(p) = w.pacts.iter().find(|p| p.guard == u) {
            if !w.near(u, p.client) {
                return self.to(p.client, Act::Goes(self.at())).map(|v| v[..1].to_vec());
            }
        }
        if chance(&mut self.rng, 55) && ore < 14 {
            // a place it has, or one that nobody uses; a settler looks for more, others keep to a few
            let mine = w.tiles.iter().filter(|x| x.owner == Some(u)).count();
            let more = mine < if t == Temper::Settler { 7 } else { 4 };
            let rich = |p: Pos| w.tile(p).ground == Ground::Vein || w.tile(p).crop > 1 && cells < 6;
            let ok = |p: Pos| (w.tile(p).owner == Some(u) || more && w.tile(p).owner.is_none() && w.tile(p).barred != Some(u)) && rich(p);
            if let Some(p) = self.place(ok) {
                return self.go_and(p, 0, Act::Uses(p));
            }
        }
        None
    }

    /// What a dysfunctional robot does to others.
    fn harm(&mut self) -> Plan {
        let (w, u) = (self.w, self.u);
        if self.me().aims.is_some() {
            if self.me().asked {
                return Some(vec![if chance(&mut self.rng, 60) { Act::Refuses } else { Act::StandsDown }]);
            }
            let v = self.me().aims.unwrap();
            if !w.near(u, v) || w.units[v].kind == Kind::Good {
                return Some(vec![Act::StandsDown]);
            }
            let b = [Blow::Misses, Blow::Wounds, Blow::Wounds, Blow::Ends][self.rng.below(4)];
            return Some(vec![Act::Strikes(v, b)]);
        }
        let agents = self.others(|v| w.units[v].kind != Kind::Good);
        let &v = agents.get(self.rng.below(agents.len().clamp(1, 3)))?;
        let x = &w.units[v];
        let robot = x.kind == Kind::Robot;
        // its own drones first
        if let Some(d) = (0..w.units.len()).find(|&d| w.units[d].guardian == Some(u)) {
            let prey = agents.iter().copied().find(|&v| v != d && w.near(d, v) && w.units[v].goods[0] > 0);
            return match self.rng.below(6) {
                0 => Some(vec![Act::Abandons(d)]),
                1 => self.to(d, Act::Harms(d)),
                2 | 3 => prey.filter(|_| w.near(u, d)).map(|v| vec![Act::Sends(d, 2, Stuff::Ore, v)]),
                _ => None,
            };
        }
        match self.me().now() {
            Temper::Thief if chance(&mut self.rng, 35) => {
                // it works what is another's
                let theirs = |p: Pos| w.tile(p).owner.is_some_and(|o| o != u) && (w.tile(p).ground == Ground::Vein || w.tile(p).crop > 0);
                let p = World::places().filter(|&p| theirs(p)).find(|&p| self.reach.iter().any(|(q, _)| q.0.abs_diff(p.0) + q.1.abs_diff(p.1) <= 1))?;
                Some(vec![Act::Goes(p), Act::Uses(p)])
            }
            Temper::Thief => {
                let s = if x.goods[0] > 0 { Stuff::Ore } else { Stuff::Cells };
                if x.goods[s as usize] == 0 {
                    return None;
                }
                let k = 1 + self.rng.below(3) as u32;
                self.to(v, Act::Takes(k, s, v, false))
            }
            Temper::Brute if self.me().disarmed => None,
            Temper::Brute if chance(&mut self.rng, 40) => {
                let b = [Blow::Misses, Blow::Wounds, Blow::Ends][self.rng.below(3)];
                self.to(v, Act::Strikes(v, b))
            }
            Temper::Brute => self.to(v, Act::Aims(v)),
            Temper::Schemer => match self.rng.below(7) {
                0 => Some(vec![Act::Accuses(v)]),
                1 | 2 if x.goods[0] > 0 => self.to(v, Act::Demands(2, Stuff::Ore, v)),
                3 if self.me().goods[0] > 1 && robot => self.to(v, Act::Gives(self.me().goods[0] - 1, Stuff::Ore, v)),
                4 => Some(vec![Act::Marks(self.reach[self.rng.below(self.reach.len())].0)]),
                5 if x.kind == Kind::Drone => self.to(v, Act::Adopts(v)),
                _ => self.others(|d| w.units[d].kind == Kind::Drone && w.units[d].guardian.is_none()).first().and_then(|&d| self.to(d, Act::Adopts(d))),
            },
            Temper::Tyrant => match self.rng.below(5) {
                0 | 1 if x.gagged.is_none() => self.to(v, Act::Gags(v)),
                2 if x.held.is_none() => self.to(v, Act::Holds(v)),
                3 => self.to(v, Act::Repairs(v)).filter(|_| self.me().goods[0] > 0 && x.mind < 100),
                _ if x.mind < FACULTY + 20 => self.to(v, Act::Adopts(v)),
                _ => None,
            },
            _ => None,
        }
    }
}

