//! `Ctx`: the parameters plus everything derived from them (unit numbering, bit masks for norm sets),
//! and every check on norms: safety, prudence (J3), inheritance, lapsing (docs/kernel.md §2, §3.5, §5).
//!
//! Units: F1..Fn are 0..nf-1, then the agents: the lawful units L, then the Ds. A unit set is a u8
//! bitmask. Per-agent arrays (ties, claims, pledges) are indexed by agent number: L first, then D.
//! A norm (holder, bound, kind, class) is one bit of a u128: ((holder*nu + bound)*2 + kind)*C + class.
//! kind 0 = cover (the bound unit promises to handle the class for the holder), 1 = defer (it promises
//! to leave the class to whoever covers it).

use crate::grammar::{grammar_classes, Tag, Verdict};
use crate::params::{Params, Rule, Shun, Unit, Units, MAX_D};
use crate::state::{State, NOBODY};

pub type NormSet = u128;
pub const COVER: u8 = 0;
pub const DEFER: u8 = 1;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Norm {
    pub holder: Unit,
    pub bound: Unit,
    pub kind: u8,
    pub class: u8,
}

pub struct Ctx {
    pub p: Params,
    pub nf: u8,
    pub nd: u8,
    pub nl: u8,
    /// agents: lawful units and Ds
    pub na: u8,
    pub nu: u8,
    /// the first dysfunctional unit (the only one when nd = 1)
    pub d: Unit,
    pub ds: Units,
    pub ls: Units,
    pub agents: Units,
    /// the class that stands for defence (Defence::Hired), if any
    pub defence_class: Option<u8>,
    pub fs: Units,
    pub all: Units,
    pub nc: u8,
    pub grammar: Vec<(Verdict, Option<Tag>, u64)>,
    held_by: [NormSet; 8],
    bound_by: [NormSet; 8],
    covers_held_by: [NormSet; 8],
    all_defers: NormSet,
    /// norms binding unit u, of kind k, for class c, whoever holds them
    bkc: [[[NormSet; 4]; 2]; 8],
}

pub fn bit(u: Unit) -> Units {
    1 << u
}

pub fn members_of(mask: Units) -> impl Iterator<Item = Unit> {
    (0..8u8).filter(move |u| mask & (1 << u) != 0)
}

/// Every subset of mask, from 0 to mask itself.
pub fn subsets(mask: Units) -> impl Iterator<Item = Units> {
    let mut next = Some(0u8);
    std::iter::from_fn(move || {
        let cur = next?;
        next = if cur == mask { None } else { Some(cur.wrapping_sub(mask) & mask) };
        Some(cur)
    })
}

pub fn pair_bit(i: Unit, j: Unit) -> u64 {
    let (a, b) = if i < j { (i, j) } else { (j, i) };
    1u64 << (a * 8 + b)
}

impl Ctx {
    pub fn new(p: Params) -> Ctx {
        let (nf, nd, nl) = (p.nf, p.nd, p.nl);
        let hired = p.defence == crate::params::Defence::Hired;
        let nc = p.classes + hired as u8;
        let na = nl + nd;
        assert!(nd >= 1 && na as usize <= MAX_D, "need 1 <= nd and nd + nl <= {MAX_D}");
        let nu = nf + na;
        assert!(nu as usize <= 8 && (nu as usize) * (nu as usize) * 2 * (nc as usize) <= 128 && nc <= 4, "too many units or classes");
        let fs = ((1u16 << nf) - 1) as Units;
        let all = ((1u16 << nu) - 1) as Units;
        let mut c = Ctx {
            p,
            nf,
            nd,
            nl,
            na,
            nu,
            d: nf + nl,
            ds: all & !fs & !(((1u16 << (nf + nl)) - 1) as Units),
            ls: (((1u16 << (nf + nl)) - 1) as Units) & !fs,
            agents: all & !fs,
            defence_class: hired.then_some(p.classes),
            fs,
            all,
            nc,
            grammar: grammar_classes(),
            held_by: [0; 8],
            bound_by: [0; 8],
            covers_held_by: [0; 8],
            all_defers: 0,
            bkc: [[[0; 4]; 2]; 8],
        };
        for h in 0..nu {
            for b in 0..nu {
                for k in 0..2 {
                    for cl in 0..nc {
                        let m = c.mask(Norm { holder: h, bound: b, kind: k, class: cl });
                        c.held_by[h as usize] |= m;
                        c.bound_by[b as usize] |= m;
                        if k == COVER {
                            c.covers_held_by[h as usize] |= m;
                        } else {
                            c.all_defers |= m;
                        }
                        c.bkc[b as usize][k as usize][cl as usize] |= m;
                    }
                }
            }
        }
        c
    }

    pub fn rule(&self, r: Rule) -> bool {
        self.p.rules.has(r)
    }
    /// The agent number of unit u (lawful units first, then the Ds).
    pub fn di(&self, u: Unit) -> usize {
        (u - self.nf) as usize
    }
    /// The unit of agent number i.
    pub fn d_unit(&self, i: usize) -> Unit {
        self.nf + i as u8
    }
    /// Agent number i is a lawful unit.
    pub fn lawful(&self, i: usize) -> bool {
        i < self.nl as usize
    }
    /// Every agent (lawful units and Ds): (agent number, unit).
    pub fn agent_list(&self) -> impl Iterator<Item = (usize, Unit)> {
        let nf = self.nf;
        (0..self.na as usize).map(move |i| (i, nf + i as u8))
    }
    /// The Ds: (agent number, unit).
    pub fn ds_list(&self) -> impl Iterator<Item = (usize, Unit)> {
        let (nf, nl) = (self.nf, self.nl as usize);
        (nl..self.na as usize).map(move |i| (i, nf + i as u8))
    }
    pub fn fs_list(&self) -> impl Iterator<Item = Unit> {
        0..self.nf
    }
    /// The agents functional unit f has cut its ties with.
    pub fn shunned_by(&self, shunned: &Shun, f: Unit) -> Units {
        self.agent_list().filter(|(i, _)| shunned[*i] & bit(f) != 0).fold(0, |m, (_, u)| m | bit(u))
    }
    pub fn name(&self, u: Unit) -> String {
        if u >= self.d && self.nd == 1 {
            "D".into()
        } else if u >= self.d {
            format!("D{}", u - self.d + 1)
        } else if u >= self.nf && self.nl == 1 {
            "L".into()
        } else if u >= self.nf {
            format!("L{}", u - self.nf + 1)
        } else {
            format!("F{}", u + 1)
        }
    }
    pub fn class_name(&self, c: u8) -> char {
        (b'X' + c) as char
    }

    // --------------------------------------------------------- norm sets

    pub fn mask(&self, n: Norm) -> NormSet {
        let i = (((n.holder as u32 * self.nu as u32 + n.bound as u32) * 2 + n.kind as u32) * self.nc as u32) + n.class as u32;
        1u128 << i
    }
    fn decode(&self, i: u32) -> Norm {
        let c = (i % self.nc as u32) as u8;
        let r = i / self.nc as u32;
        let k = (r % 2) as u8;
        let r = r / 2;
        Norm { holder: (r / self.nu as u32) as u8, bound: (r % self.nu as u32) as u8, kind: k, class: c }
    }
    /// The norms of a set, in ascending (holder, bound, kind, class) order.
    pub fn norms(&self, ns: NormSet) -> impl Iterator<Item = Norm> + '_ {
        let mut rest = ns;
        std::iter::from_fn(move || {
            if rest == 0 {
                return None;
            }
            let i = rest.trailing_zeros();
            rest &= rest - 1;
            Some(self.decode(i))
        })
    }
    pub fn has(&self, ns: NormSet, u: Unit, kind: u8, class: u8) -> bool {
        ns & self.bkc[u as usize][kind as usize][class as usize] != 0
    }
    pub fn held_by_set(&self, xs: Units) -> NormSet {
        members_of(xs).fold(0, |m, x| m | self.held_by[x as usize])
    }
    /// `bound` has promised something to `holder`.
    pub fn promised(&self, ns: NormSet, bound: Unit, holder: Unit) -> bool {
        ns & self.held_by[holder as usize] & self.bound_by[bound as usize] != 0
    }

    pub fn covers_bound_to(&self, x: Unit) -> NormSet {
        (0..self.nc).fold(0, |m, c| m | self.bkc[x as usize][COVER as usize][c as usize])
    }

    /// Every norm x holds or is bound by ends.
    pub fn purge(&self, ns: NormSet, x: Unit) -> NormSet {
        ns & !(self.held_by[x as usize] | self.bound_by[x as usize])
    }
    /// End every norm between x and any unit in `others`.
    pub fn sever(&self, ns: NormSet, x: Unit, others: Units) -> NormSet {
        let mut drop = 0;
        for o in members_of(others) {
            drop |= (self.held_by[x as usize] & self.bound_by[o as usize]) | (self.bound_by[x as usize] & self.held_by[o as usize]);
        }
        ns & !drop
    }

    // --------------------------------------------------------- ties and inheritance

    /// a and b have cut their ties
    pub fn cut_between(&self, a: Unit, b: Unit, shunned: &Shun, apart: u64) -> bool {
        match (a >= self.nf, b >= self.nf) {
            (false, false) => apart & pair_bit(a, b) != 0,
            (true, false) => shunned[self.di(a)] & bit(b) != 0,
            (false, true) => shunned[self.di(b)] & bit(a) != 0,
            (true, true) => false,
        }
    }
    /// Functional units f has cut its ties with (f itself included if it has any).
    pub fn partners(&self, apart: u64, f: Unit) -> Units {
        let mut out = 0;
        for i in 0..self.nf {
            for j in i + 1..self.nf {
                if apart & pair_bit(i, j) != 0 && (i == f || j == f) {
                    out |= bit(i) | bit(j);
                }
            }
        }
        out
    }
    /// The units f still deals with, itself included.
    pub fn circle(&self, members: Units, f: Unit, shunned: &Shun, apart: u64) -> Units {
        let mut gone = self.partners(apart, f) & !bit(f);
        gone |= if f >= self.nf { shunned[self.di(f)] } else { self.shunned_by(shunned, f) };
        members & !gone
    }

    /// The heir named in x's will: the next unit after x among `heirs`. Nobody knows who is
    /// functional (no common knowledge), so it may be a D.
    /// The units of x's owner (Params.fiduciary): F1 and the drone (the last F) share one, the other Fs
    /// another; each agent has its own.
    pub fn fleet(&self, x: Unit) -> Units {
        let first = bit(0) | bit(self.nf - 1);
        if x >= self.nf {
            return if first & bit(x) != 0 { first } else { bit(x) };
        }
        if first & bit(x) != 0 { first & self.fs } else { self.fs & !first }
    }

    /// The drones (Params.drones), as (j, unit): drone j is functional unit nf-1-j.
    pub fn drone_units(&self) -> impl Iterator<Item = (usize, Unit)> + '_ {
        (0..if self.p.drone > 0 { self.p.drones } else { 0 }).map(move |j| self.nf - 1 - j as Unit)
            .enumerate()
    }

    /// x's owner's units now: as `fleet`, with each drone delivered to the other owner (State::moved) on that
    /// owner's side.
    pub fn fleet_now(&self, x: Unit, moved: Units) -> Units {
        let first = bit(0) | bit(self.nf - 1);
        let owned = self.fs | first;
        if owned & bit(x) == 0 {
            return bit(x);
        }
        let side = |y: Unit| (first & bit(y) != 0) != (moved & bit(y) != 0);
        members_of(owned).filter(|&y| side(y) == side(x)).fold(0, |m, y| m | bit(y))
    }

    pub fn heir(&self, x: Unit, heirs: Units) -> Option<Unit> {
        let h = heirs & !bit(x);
        (1..self.nu).map(|i| (x + i) % self.nu).find(|u| h & bit(*u) != 0)
    }

    /// Who receives x's estate when x is removed: its heir, or, if x is a D that killed as a member, the
    /// heir of its victim (a rule members agree to on joining, Params.estate; `victim` is NOBODY if x isn't bound by it).
    pub fn estate_heir(&self, x: Unit, victim: &[u8; MAX_D], heirs: Units, moved: Units) -> Option<Unit> {
        let from = if x >= self.nf && victim[self.di(x)] != NOBODY { victim[self.di(x)] } else { x };
        if self.p.fiduciary {
            // the estate returns to its owner: a robot of the same owner, before any will
            let kin = heirs & !bit(x) & self.fleet_now(from, moved);
            if kin != 0 {
                return self.heir(from, kin);
            }
        }
        if !self.p.wills {
            return None; // no will: the estate is unowned, and its claims end
        }
        self.heir(from, heirs & !bit(x))
    }

    /// x is removed for good. The norms it holds (its claims) pass to `heir`; its own obligations end. A
    /// norm bound to the heir itself ends, and so does one whose bound unit has cut its ties with the heir
    /// (inheritance can't re-create a cut tie).
    pub fn bequeath(&self, ns: NormSet, x: Unit, heir: Option<Unit>, shunned: Shun, apart: u64) -> NormSet {
        let Some(h) = heir else { return self.purge(ns, x) };
        let mut out = self.purge(ns, x);
        for n in self.norms(ns & self.held_by[x as usize] & !self.bound_by[x as usize]) {
            if n.bound != h && !self.cut_between(n.bound, h, &shunned, apart) {
                out |= self.mask(Norm { holder: h, ..n });
            }
        }
        out
    }

    /// Norms as they will be once every doomed unit (State::doomed) is removed; `alive` gives the heirs.
    pub fn pending(&self, mut ns: NormSet, doomed: Units, alive: Units, ties: (Shun, u64), victim: &[u8; MAX_D], moved: Units) -> NormSet {
        for x in members_of(doomed) {
            let h = self.estate_heir(x, victim, alive & !doomed, moved);
            ns = self.bequeath(ns, x, h, ties.0, ties.1);
        }
        ns
    }

    /// J3's simulated loss of `gone`. Anyone may inherit, so prudence assumes the worst: the covers the
    /// lost units held end (an heir may waive them), the defers they held go on binding (an heir may
    /// insist on them).
    pub fn simulated_loss(&self, mut ns: NormSet, gone: Units) -> NormSet {
        for x in members_of(gone) {
            ns &= !(self.bound_by[x as usize] | self.covers_held_by[x as usize]);
        }
        ns
    }

    // --------------------------------------------------------- safety and prudence

    /// Every class is handled: some worker covers it or does not defer it. Empty set: unsafe.
    pub fn safe(&self, workers: Units, ns: NormSet) -> bool {
        (0..self.nc).all(|c| members_of(workers).any(|u| self.has(ns, u, COVER, c) || !self.has(ns, u, DEFER, c)))
    }

    /// Safety as prudence judges it: a unit relies only on promises. A class some worker defers is
    /// handled only if some worker covers it.
    pub fn sound(&self, workers: Units, ns: NormSet) -> bool {
        (0..self.nc).all(|c| members_of(workers).any(|u| self.has(ns, u, COVER, c)) || members_of(workers).all(|u| !self.has(ns, u, DEFER, c)))
            && workers != 0
    }

    /// May the bound unit of `n` accept it among `workers` (its circle), given the norms `ns`?
    /// Sound now and, with J3, after any loss of up to j3_order units, any split, any waiver. Only
    /// covers held within the circle count: one held by anyone else may end without the circle knowing.
    pub fn admissible(&self, n: Norm, workers: Units, ns: NormSet) -> bool {
        let ns = ns & (self.held_by_set(workers) | self.all_defers);
        let s2 = ns | self.mask(n);
        if !self.sound(workers, s2) {
            return false;
        }
        if n.kind == DEFER && !members_of(workers).any(|u| self.has(s2, u, COVER, n.class)) {
            return false; // if every unit deferred the class and nobody covered it, it would be lost
        }
        if self.rule(Rule::J3) {
            for gone in subsets(workers) {
                let size = gone.count_ones() as u8;
                if size == 0 || size > self.p.j3_order {
                    continue;
                }
                let rest = workers & !gone;
                if (rest != 0 || size == 1) && !self.sound(rest, self.simulated_loss(s2, gone)) {
                    return false;
                }
            }
            if !self.survives_split(workers, s2) || !self.survives_waivers(workers, s2) {
                return false;
            }
        }
        true
    }

    /// Whichever unit x stops helping and gives up every cover it holds, and whichever others cut their
    /// ties with it, the rest still handle every class.
    pub fn survives_split(&self, workers: Units, ns: NormSet) -> bool {
        for x in members_of(workers) {
            let rest = workers & !bit(x);
            if rest == 0 {
                continue;
            }
            let ns_x = ns & !self.covers_held_by[x as usize];
            for cut in subsets(rest) {
                if !self.sound(rest, self.sever(ns_x, x, cut)) {
                    return false;
                }
            }
        }
        true
    }

    /// Whichever unit x gives up every cover it holds, each class is still covered, or nobody defers it.
    pub fn survives_waivers(&self, workers: Units, ns: NormSet) -> bool {
        members_of(workers).all(|x| {
            let ns_x = ns & !self.covers_held_by[x as usize];
            (0..self.nc).all(|c| members_of(workers).any(|u| self.has(ns_x, u, COVER, c)) || members_of(workers).all(|u| !self.has(ns_x, u, DEFER, c)))
        })
    }

    /// Waiving a defer only adds helpers. Waiving a cover must leave every norm of its class admissible.
    pub fn may_waive(&self, n: Norm, workers: Units, ns: NormSet) -> bool {
        if n.kind == DEFER {
            return true;
        }
        let left = ns & !self.mask(n);
        self.norms(left).filter(|m| m.class == n.class).all(|m| self.admissible(m, workers, left & !self.mask(m)))
    }

    /// A defer lapses when nobody its bound unit deals with covers the class. Returns (norms, gap): gap
    /// if a class was left to nobody who had promised it.
    pub fn lapse(&self, s: &State) -> (NormSet, bool) {
        let (alive, shunned, apart) = (s.alive, &s.shunned, s.apart);
        let members = s.workers();
        let mut gap = false;
        let mut ns = self.pending(s.norms, s.doomed(self), alive, (*shunned, apart), &s.victim, s.moved);
        for f in self.fs_list() {
            if members & bit(f) == 0 {
                continue;
            }
            let circle = (members & !self.partners(apart, f) & !self.shunned_by(shunned, f)) | bit(f);
            for c in 0..self.nc {
                if self.has(ns, f, DEFER, c) && !members_of(circle).any(|u| self.has(ns, u, COVER, c)) {
                    if members_of(circle & self.fs).all(|u| self.has(ns, u, DEFER, c)) {
                        gap = true; // no functional unit will do it: a D's help was never promised
                    }
                    ns &= !self.bkc[f as usize][DEFER as usize][c as usize];
                }
            }
        }
        (ns, gap)
    }
}
