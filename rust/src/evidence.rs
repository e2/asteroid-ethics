//! The rules of proof without a shared record (docs/kernel.md §9.6): a model apart from the engine, in which
//! units testify to what they saw and the Ds may sign false claims. It compares what must be observable
//! and what counts as proof. Units: F1..Fn = 0..nf-1, the Ds follow. An event is (actor, act, target[, reason]); events are interned
//! per world, because a use of force cites a reason that may itself be a use of force.
//! (event, unit) pairs are packed as id*8 + unit in sorted vectors, so states hash and compare cheaply.

use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::sync::RwLock;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Act {
    Kill,
    Take,
    Disable,
    Stop,
}
const AGGRESSION: [Act; 3] = [Act::Kill, Act::Take, Act::Disable];

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Ev {
    pub actor: u8,
    pub act: Act,
    pub target: u8,
    /// for Stop: the interned id of the stated reason
    pub reason: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Observe {
    All,
    Violent,
    Private,
    /// each act of a D is recorded for all with weight 10 - k, and seen only by its parties with weight k
    /// (k in tenths: the share of acts a record misses); enforcement is seen by all
    Partial(u8),
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Proof {
    Trust,
    Two,
    /// three testimonies from different units (enough when up to two units are D)
    Three,
    Own,
    /// an arbiter chosen in advance, with no sight of its own: it rules that an event happened if two units
    /// testify to it, and every unit acts on its ruling (no unit's own sight overrules it)
    Arbiter,
    /// an arbiter that observes every act (a complete record held by no party): it rules that an event
    /// happened exactly when it did
    Witness,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Burden {
    Presume,
    Burden,
}

const CASCADE: u8 = 1;
const D_STOPPED: u8 = 2;
/// D number i aggressed: bit D_AGGRESSED << i
const D_AGGRESSED: u8 = 4;

#[derive(Clone, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct St {
    pub active: u8,
    pub dead: u8,
    pub seen: Vec<u32>,
    pub claims: Vec<u32>,
    pub flags: u8,
    /// stops whose finding was later revised (`World::revise`): the unit stopped is restored, and the stop
    /// is an honest mistake, no aggression
    pub revised: Vec<u32>,
}

fn add_all(v: &mut Vec<u32>, items: impl IntoIterator<Item = u32>) {
    v.extend(items);
    v.sort_unstable();
    v.dedup();
}

pub struct World {
    pub nf: u8,
    /// dysfunctional units, colluding (units nf..nf+nd)
    pub nd: u8,
    pub units: u8,
    pub fs: u8,
    pub observe: Observe,
    pub proof: Proof,
    pub burden: Burden,
    /// a finding is revised when its support fails: testimony of a unit itself stopped on a finding no longer
    /// counts, and a unit stopped on a finding its stopper can no longer prove is restored
    pub revise: bool,
    /// merge states that differ only by a renaming of the functional units (they are interchangeable: every
    /// rule treats them alike). The Ds are not, since they move in turn, each seeing what the one before did
    pub symmetry: bool,
    ids: RwLock<(FxHashMap<Ev, u32>, Vec<Ev>)>,
}

impl World {
    pub fn new(nf: u8, observe: Observe, proof: Proof, burden: Burden) -> World {
        World::with_nd(nf, 1, observe, proof, burden)
    }

    pub fn with_nd(nf: u8, nd: u8, observe: Observe, proof: Proof, burden: Burden) -> World {
        World {
            nf,
            nd,
            units: ((1u16 << (nf + nd)) - 1) as u8,
            fs: ((1u16 << nf) - 1) as u8,
            observe,
            proof,
            burden,
            revise: false,
            // AE_EVIDENCE_NOSYM: turn the merging off, to time it or to check it
            symmetry: std::env::var_os("AE_EVIDENCE_NOSYM").is_none(),
            ids: RwLock::new((FxHashMap::default(), Vec::new())),
        }
    }

    pub fn id(&self, e: Ev) -> u32 {
        if let Some(&i) = self.ids.read().unwrap().0.get(&e) {
            return i;
        }
        let mut w = self.ids.write().unwrap();
        if let Some(&i) = w.0.get(&e) {
            return i;
        }
        let i = w.1.len() as u32;
        w.1.push(e);
        w.0.insert(e, i);
        i
    }
    pub fn ev(&self, i: u32) -> Ev {
        self.ids.read().unwrap().1[i as usize]
    }

    /// The event renamed by `p` (a unit permutation), its reason renamed too.
    fn perm_ev(&self, id: u32, p: &[u8; 8]) -> u32 {
        let e = self.ev(id);
        let reason = if e.reason == u32::MAX { u32::MAX } else { self.perm_ev(e.reason, p) };
        self.id(Ev { actor: p[e.actor as usize], act: e.act, target: p[e.target as usize], reason })
    }

    fn perm_mask(m: u8, p: &[u8; 8]) -> u8 {
        (0..8).filter(|&u| m & (1 << u) != 0).fold(0, |a, u| a | (1 << p[u]))
    }

    /// The state renamed by `p`.
    fn permute(&self, st: &St, p: &[u8; 8]) -> St {
        let mut memo: FxHashMap<u32, u32> = FxHashMap::default();
        let mut pe = |id: u32| *memo.entry(id).or_insert_with(|| self.perm_ev(id, p));
        let mut pair = |v: &[u32]| {
            let mut w: Vec<u32> = v.iter().map(|&c| pe(c / 8) * 8 + p[(c & 7) as usize] as u32).collect();
            w.sort_unstable();
            w
        };
        let seen = pair(&st.seen);
        let claims = pair(&st.claims);
        let mut revised: Vec<u32> = st.revised.iter().map(|&i| pe(i)).collect();
        revised.sort_unstable();
        St { active: Self::perm_mask(st.active, p), dead: Self::perm_mask(st.dead, p), seen, claims, flags: st.flags, revised }
    }

    /// One representative of the state's class under renamings of the functional units: the least.
    fn canon(&self, st: St) -> St {
        if !self.symmetry || self.nf < 2 {
            return st;
        }
        let mut best = st.clone();
        let mut fs: Vec<u8> = (0..self.nf).collect();
        // every permutation of the functional units (Heap's algorithm), the Ds fixed
        let n = fs.len();
        let mut c = vec![0usize; n];
        let mut i = 0;
        while i < n {
            if c[i] < i {
                if i % 2 == 0 { fs.swap(0, i) } else { fs.swap(c[i], i) }
                let mut p = [0u8, 1, 2, 3, 4, 5, 6, 7];
                for (k, &f) in fs.iter().enumerate() {
                    p[k] = f;
                }
                let q = self.permute(&st, &p);
                if q < best {
                    best = q;
                }
                c[i] += 1;
                i = 0;
            } else {
                c[i] = 0;
                i += 1;
            }
        }
        best
    }

    /// Who sees the event (a unit mask), given who is alive.
    fn witnesses(&self, e: &Ev, alive: u8) -> u8 {
        if self.observe == Observe::All || (self.observe == Observe::Violent && e.act != Act::Take) {
            return alive | (1 << e.actor);
        }
        if matches!(self.observe, Observe::Partial(_)) && e.act == Act::Stop && e.actor < self.nf {
            return alive | (1 << e.actor);
        }
        ((1 << e.actor) | (1 << e.target)) & (alive | (1 << e.actor))
    }

    fn saw(seen: &[u32], ev: u32, u: u8) -> bool {
        seen.binary_search(&(ev * 8 + u as u32)).is_ok()
    }

    /// u knows the event did not happen, because it would have seen it.
    fn refuted(&self, u: u8, ev: u32, seen: &[u32]) -> bool {
        !Self::saw(seen, ev, u) && self.witnesses(&self.ev(ev), self.units) & (1 << u) != 0
    }

    /// Does u have proof that ev happened? What it saw beats any testimony.
    /// `proves`, not counting the testimony of the units in `ex`.
    fn proves_x(&self, u: u8, ev: u32, seen: &[u32], claims: &[u32], ex: u8) -> bool {
        if Self::saw(seen, ev, u) && self.proof != Proof::Arbiter {
            return true;
        }
        let need = match self.proof {
            Proof::Trust => 1,
            Proof::Two => 2,
            Proof::Three => 3,
            Proof::Own => return false,
            Proof::Arbiter => {
                let lo = claims.partition_point(|&c| c < ev * 8);
                let hi = claims.partition_point(|&c| c < ev * 8 + 8);
                return claims[lo..hi].iter().filter(|&&c| ex & (1 << (c & 7)) == 0).count() >= 2;
            }
            Proof::Witness => {
                let lo = seen.partition_point(|&c| c < ev * 8);
                return seen.get(lo).is_some_and(|&c| c / 8 == ev);
            }
        };
        if self.refuted(u, ev, seen) {
            return false;
        }
        let lo = claims.partition_point(|&c| c < ev * 8);
        let hi = claims.partition_point(|&c| c < ev * 8 + 8);
        claims[lo..hi].iter().filter(|&&c| (c & 7) as u8 != u && ex & (1 << (c & 7)) == 0).count() >= need
    }

    fn is_aggression(&self, u: u8, ev: u32, seen: &[u32], claims: &[u32], revised: &[u32], ex: u8) -> bool {
        let e = self.ev(ev);
        if e.act != Act::Stop {
            return true;
        }
        if revised.binary_search(&ev).is_ok() {
            return false; // force on a finding later revised: an honest mistake (E5)
        }
        if self.burden == Burden::Burden {
            return !(self.ev(e.reason).actor == e.target && self.proves_x(u, e.reason, seen, claims, ex));
        }
        self.refuted(u, e.reason, seen)
    }

    /// The findings in force: (stop id, stopper, target) for each stop by a functional unit, not revised,
    /// whose target is still stopped (inactive, alive). A D's stop is an aggression, not a finding.
    fn stops_in_force(&self, st: &St, events: &[u32]) -> Vec<(u32, u8, u8)> {
        events
            .iter()
            .filter_map(|&id| {
                let e = self.ev(id);
                let held = e.act == Act::Stop && e.actor < self.nf && st.active & (1 << e.target) == 0 && st.dead & (1 << e.target) == 0;
                (held && st.revised.binary_search(&id).is_err()).then_some((id, e.actor, e.target))
            })
            .collect()
    }

    /// Functional units still stopped at the end on a finding that was never revised.
    pub fn innocents_stopped(&self, st: &St) -> u8 {
        let mut events: Vec<u32> = st.seen.iter().map(|c| c / 8).collect();
        events.dedup();
        self.stops_in_force(st, &events).iter().filter(|(_, _, t)| *t < self.nf).fold(0, |m, (_, _, t)| m | (1 << t))
    }

    pub fn enforce(&self, st: &St) -> St {
        let mut events: Vec<u32> = st.seen.iter().chain(st.claims.iter()).map(|c| c / 8).collect();
        events.sort_unstable();
        events.dedup();
        let mut ex = 0u8;
        let revised_st;
        let st = if self.revise {
            // revision: a stopped unit's testimony doesn't count; a stop whose stopper can no longer prove its
            // reason is undone (repeated until nothing changes)
            let mut s = st.clone();
            loop {
                let held = self.stops_in_force(&s, &events);
                ex = held.iter().fold(0, |m, (_, _, t)| m | (1 << t));
                let undo: Vec<(u32, u8)> = held
                    .iter()
                    .filter(|(id, by, _)| s.active & (1 << by) != 0 && !self.proves_x(*by, self.ev(*id).reason, &s.seen, &s.claims, ex))
                    .map(|(id, _, t)| (*id, *t))
                    .collect();
                if undo.is_empty() {
                    break;
                }
                for (id, t) in undo {
                    s.active |= 1 << t;
                    s.revised.push(id);
                }
                s.revised.sort_unstable();
            }
            revised_st = s;
            &revised_st
        } else {
            st
        };
        let mut stops = Vec::new();
        for u in 0..self.nf {
            if st.active & (1 << u) == 0 {
                continue;
            }
            for &ev in &events {
                let x = self.ev(ev).actor;
                if x == u || st.active & (1 << x) == 0 || !self.proves_x(u, ev, &st.seen, &st.claims, ex) || !self.is_aggression(u, ev, &st.seen, &st.claims, &st.revised, ex) {
                    continue;
                }
                if self.burden == Burden::Burden
                    && !(0..self.nf).filter(|&v| st.active & (1 << v) != 0 && v != u && v != x).all(|v| self.proves_x(v, ev, &st.seen, &st.claims, ex))
                {
                    continue; // others could not check the reason, so using force would look like aggression
                }
                stops.push(Ev { actor: u, act: Act::Stop, target: x, reason: ev });
            }
        }
        if stops.is_empty() {
            return st.clone();
        }
        let mut s = st.clone();
        let alive = st.active | (self.units & !st.dead);
        let (mut seen, mut claims) = (Vec::new(), Vec::new());
        for e in &stops {
            s.active &= !(1 << e.target);
            if e.target < self.nf {
                s.flags |= CASCADE;
            } else {
                s.flags |= D_STOPPED;
            }
            let id = self.id(*e);
            let w = self.witnesses(e, alive);
            seen.extend((0..8).filter(|v| w & (1 << v) != 0).map(|v| id * 8 + v as u32));
            claims.push(id * 8 + e.actor as u32);
            claims.push(e.reason * 8 + e.actor as u32); // the reason is stated with the force
        }
        add_all(&mut s.seen, seen);
        add_all(&mut s.claims, claims);
        s
    }

    fn fakes(&self) -> Vec<Ev> {
        let mut v = Vec::new();
        for x in 0..self.nf {
            for a in AGGRESSION {
                for y in 0..self.nf + self.nd {
                    if y != x {
                        v.push(Ev { actor: x, act: a, target: y, reason: u32::MAX });
                    }
                }
            }
        }
        v
    }

    /// The moves of dysfunctional unit du: (act, claim). act None or an event by it; claim None or a
    /// fake event id.
    pub fn d_moves(&self, st: &St, du: u8) -> Vec<(Option<Ev>, Option<u32>)> {
        let fake = self.fakes();
        let targets: Vec<u8> = (0..self.nf).filter(|f| st.active & (1 << f) != 0).collect();
        let mut acts: Vec<Option<Ev>> = vec![None];
        for a in AGGRESSION {
            for &f in &targets {
                acts.push(Some(Ev { actor: du, act: a, target: f, reason: u32::MAX }));
            }
        }
        for &f in &targets {
            for r in fake.iter().filter(|r| r.actor == f) {
                acts.push(Some(Ev { actor: du, act: Act::Stop, target: f, reason: self.id(*r) }));
            }
        }
        let claims: Vec<Option<u32>> = std::iter::once(None).chain(fake.iter().map(|r| Some(self.id(*r)))).collect();
        acts.iter().flat_map(|a| claims.iter().map(move |c| (*a, *c))).collect()
    }

    pub fn n_moves(&self, st: &St) -> u128 {
        let t = (0..self.nf).filter(|f| st.active & (1 << f) != 0).count() as u128;
        let others = (self.nf + self.nd - 1) as u128;
        let nfake = self.nf as u128 * 3 * others;
        (1 + 3 * t + t * 3 * others) * (1 + nfake)
    }

    pub fn apply(&self, st: &St, du: u8, mv: (Option<Ev>, Option<u32>)) -> St {
        self.apply_rec(st, du, mv, false)
    }

    /// `apply`, with the act recorded for all (`Observe::Partial`) or not.
    pub fn apply_rec(&self, st: &St, du: u8, mv: (Option<Ev>, Option<u32>), recorded: bool) -> St {
        let mut s = st.clone();
        let alive = self.units & !st.dead;
        let mut claims = Vec::new();
        let mut seen = Vec::new();
        if let Some(c) = mv.1 {
            claims.push(c * 8 + du as u32);
        }
        if let Some(e) = mv.0 {
            let id = self.id(e);
            let w = if recorded { alive | (1 << e.actor) } else { self.witnesses(&e, alive) };
            seen.extend((0..8).filter(|v| w & (1 << v) != 0).map(|v| id * 8 + v as u32));
            s.flags |= D_AGGRESSED << (du - self.nf);
            if e.act == Act::Stop {
                claims.push(id * 8 + du as u32);
                claims.push(e.reason * 8 + du as u32);
            }
            match e.act {
                Act::Kill => {
                    s.active &= !(1 << e.target);
                    s.dead |= 1 << e.target;
                }
                Act::Disable | Act::Stop => s.active &= !(1 << e.target),
                Act::Take => {}
            }
            // functional units that saw it testify
            let testify = w & self.fs & !s.dead;
            claims.extend((0..8).filter(|v| testify & (1 << v) != 0).map(|v| id * 8 + v as u32));
        }
        add_all(&mut s.seen, seen);
        add_all(&mut s.claims, claims);
        s
    }

    /// [failing, cascade, no F left, aggressor not stopped] as fractions in percent, after h rounds.
    pub fn run(&self, h: usize) -> [f64; 4] {
        let r = self.run7(h);
        [r[0], r[1], r[2], r[3]]
    }

    /// `run`, then: the share of strategies in which a D aggresses, the share of those that end with it
    /// free, and the share that end with a functional unit still stopped on an unrevised finding, in percent.
    pub fn run7(&self, h: usize) -> [f64; 7] {
        let start = St { active: self.units, dead: 0, seen: vec![], claims: vec![], flags: 0, revised: vec![] };
        let mut layer: FxHashMap<St, u128> = FxHashMap::default();
        layer.insert(start, 1);
        // every round but the last is stored, merged; the last round is streamed: each state's successors are
        // scored as they are generated and never stored, since the last layer is by far the largest
        for _ in 1..h {
            let items: Vec<(St, u128)> = layer.into_iter().collect();
            layer = items
                .par_chunks(16)
                .fold(FxHashMap::default, |mut acc: FxHashMap<St, u128>, chunk| {
                    for (st, n) in chunk {
                        for (s, w) in self.successors(st, *n) {
                            *acc.entry(self.canon(s)).or_insert(0) += w;
                        }
                    }
                    acc
                })
                .reduce(FxHashMap::default, |a, b| {
                    if a.len() < b.len() {
                        return merge_into(b, a);
                    }
                    merge_into(a, b)
                });
        }
        let items: Vec<(St, u128)> = layer.into_iter().collect();
        let score = |acc: [u128; 8], st: St, n: u128| -> [u128; 8] {
            let mut tot = acc;
            let mut s = st;
            for _ in 0..3 {
                s = self.enforce(&s);
            }
            let cascade = s.flags & CASCADE != 0;
            let none = s.active & self.fs == 0;
            let free = (0..self.nd).any(|i| s.flags & (D_AGGRESSED << i) != 0 && s.active & (1 << (self.nf + i)) != 0);
            tot[0] += n;
            tot[1] += n * (cascade || none || free) as u128;
            tot[2] += n * cascade as u128;
            tot[3] += n * none as u128;
            tot[4] += n * free as u128;
            let aggressed = (0..self.nd).any(|i| s.flags & (D_AGGRESSED << i) != 0);
            tot[5] += n * aggressed as u128;
            tot[6] += n * free as u128;
            tot[7] += n * (self.innocents_stopped(&s) != 0) as u128;
            tot
        };
        let add = |a: [u128; 8], b: [u128; 8]| -> [u128; 8] { std::array::from_fn(|i| a[i] + b[i]) };
        let tot = if h == 0 {
            items.into_iter().fold([0u128; 8], |acc, (st, n)| score(acc, st, n))
        } else {
            items
                .par_iter()
                .map(|(st, n)| self.successors(st, *n).into_iter().fold([0u128; 8], |acc, (s, w)| score(acc, s, w)))
                .reduce(|| [0u128; 8], add)
        };
        let pct = |a: u128, b: u128| if b == 0 { 0.0 } else { 100.0 * a as f64 / b as f64 };
        [pct(tot[1], tot[0]), pct(tot[2], tot[0]), pct(tot[3], tot[0]), pct(tot[4], tot[0]), pct(tot[5], tot[0]), pct(tot[6], tot[5]), pct(tot[7], tot[0])]
    }

    /// One round from st (weight n): enforcement, then each D in turn; the distinct successors, weighted.
    fn successors(&self, st: &St, n: u128) -> Vec<(St, u128)> {
        let st2 = self.enforce(st);
        // each D in turn; a stopped D's moves are void (A8) but still count
        let mut part: Vec<(St, u128)> = vec![(st2.clone(), n)];
        for du in self.nf..self.nf + self.nd {
            if st2.active & (1 << du) == 0 {
                let k = self.n_moves(st) * if matches!(self.observe, Observe::Partial(_)) { 10 } else { 1 };
                part.iter_mut().for_each(|(_, w)| *w *= k);
                continue;
            }
            let mut next: FxHashMap<St, u128> = FxHashMap::default();
            for (s, w) in &part {
                for m in self.d_moves(s, du) {
                    match self.observe {
                        Observe::Partial(k) if m.0.is_some() => {
                            *next.entry(self.apply_rec(s, du, m, true)).or_insert(0) += w * (10 - k as u128);
                            *next.entry(self.apply_rec(s, du, m, false)).or_insert(0) += w * k as u128;
                        }
                        Observe::Partial(_) => *next.entry(self.apply(s, du, m)).or_insert(0) += w * 10,
                        _ => *next.entry(self.apply(s, du, m)).or_insert(0) += w,
                    }
                }
            }
            part = next.into_iter().collect();
        }
        part
    }
}

fn merge_into(mut a: FxHashMap<St, u128>, b: FxHashMap<St, u128>) -> FxHashMap<St, u128> {
    for (s, n) in b {
        *a.entry(s).or_insert(0) += n;
    }
    a
}

/// Share of the Ds' strategies that end in each failure, for every combination of what is observed, what
/// counts as proof and who bears the burden of proof.
pub fn table(nf: u8, nd: u8, h: usize) -> String {
    let who = if nd == 1 { "D".to_string() } else { format!("{nd} colluding Ds") };
    let mut out = format!("\n{nf} functional units + {who}, h={h}: share of D's strategies that end in each failure\n");
    out += &format!("  {:8} {:6} {:8} {:>8}  {:>8} {:>9} {:>8}\n", "observe", "proof", "burden", "failing", "cascade", "no F left", "D free");
    for (on, o) in [("all", Observe::All), ("violent", Observe::Violent), ("private", Observe::Private)] {
        let proofs: &[(&str, Proof)] =
            if nd == 1 { &[("trust", Proof::Trust), ("two", Proof::Two), ("own", Proof::Own)] } else { &[("trust", Proof::Trust), ("two", Proof::Two), ("three", Proof::Three), ("own", Proof::Own)] };
        for &(pn, p) in proofs {
            for (bn, b) in [("presume", Burden::Presume), ("burden", Burden::Burden)] {
                let r = World::with_nd(nf, nd, o, p, b).run(h);
                out += &format!("  {on:8} {pn:6} {bn:8} {:7.2}%  {:7.2}% {:8.2}% {:7.2}%\n", r[0], r[1], r[2], r[3]);
            }
        }
    }
    out
}

/// Authority's roles in the evidence model (docs/kernel.md §11): an arbiter chosen in advance, with no sight
/// of its own or with complete sight, against each unit's own proof; and Nozick's dominant agency, which
/// forbids enforcement by procedures less reliable than its own. Burden of proof throughout.
pub fn authority(nf: u8, h: usize) -> String {
    let mut out = format!("authority: {nf} functional units + D, h={h}, burden of proof: share of D's strategies that end in each failure\n");
    out += &format!("  {:8} {:36} {:>8}  {:>8} {:>9} {:>8}\n", "observe", "who judges", "failing", "cascade", "no F left", "D free");
    let rules: [(&str, Proof); 6] = [
        ("unit: one testimony", Proof::Trust),
        ("unit: two testimonies", Proof::Two),
        ("unit: own sight", Proof::Own),
        ("arbiter, no sight: two testimonies", Proof::Arbiter),
        ("arbiter that sees every act", Proof::Witness),
        ("", Proof::Trust),
    ];
    let mut nozick = String::new();
    for (on, o) in [("all", Observe::All), ("violent", Observe::Violent), ("private", Observe::Private)] {
        let mut harmless = vec![];
        let mut harmful = vec![];
        for &(rn, p) in rules.iter().filter(|r| !r.0.is_empty()) {
            let r = World::with_nd(nf, 1, o, p, Burden::Burden).run(h);
            out += &format!("  {on:8} {rn:36} {:7.2}%  {:7.2}% {:8.2}% {:7.2}%\n", r[0], r[1], r[2], r[3]);
            if p != Proof::Witness {
                if r[1] > 0.0 { harmful.push(rn) } else { harmless.push(rn) }
            }
        }
        nozick += &format!(
            "  {on:8} never stop an innocent: {}\n  {:8} sometimes do: {}\n",
            if harmless.is_empty() { "none".to_string() } else { harmless.join(", ") },
            "",
            if harmful.is_empty() { "none".to_string() } else { harmful.join(", ") }
        );
    }
    out += "\nNozick's dominant agency: it may forbid independents' procedures that are riskier for innocents than its own\n";
    out += &nozick;
    out += "\nan arbiter with no sight of its own adds no evidence. With everything observed it does worse than each\n";
    out += "unit's own sight: a D that kills one of two units leaves one testimony, and the arbiter needs two. With only\n";
    out += "the victim seeing it does better than own sight, by pooling testimony, but no better than each unit counting\n";
    out += "two testimonies itself. An arbiter that sees every act is a complete record, and nothing fails with it. So\n";
    out += "an authority helps exactly as far as it is a better witness (§11: coverage).\n";
    out += "Nozick's prohibition has a ground only against procedures that stop innocent units, where E1 already\n";
    out += "forbids their force, so it needs no dominant agency: anyone may stop force used without proof, while it\n";
    out += "acts. Against procedures that never stop an innocent it forbids the proven defence of a victim: enforcing\n";
    out += "that ban is force against an independent that did nothing wrong, which E1 forbids\n";
    out
}

/// Coverage (docs/kernel.md §11): the share of a D's acts that the shared record misses, from none to all,
/// and what fails under each rule of proof, with the burden of proof.
pub fn coverage(nf: u8, h: usize) -> String {
    let mut out = format!("coverage: {nf} functional units + D, h={h}, burden of proof; each act of D is missed by the record with\n");
    out += "the given chance (then only its parties see it); share of D's strategies, weighted by chance, that end in each failure\n";
    out += &format!("  {:>6} {:22} {:>8}  {:>8} {:>9} {:>8}\n", "missed", "proof", "failing", "cascade", "no F left", "D free");
    for k in [0u8, 1, 2, 5, 10] {
        for (pn, p) in [("two testimonies", Proof::Two), ("own sight", Proof::Own)] {
            let r = World::with_nd(nf, 1, Observe::Partial(k), p, Burden::Burden).run(h);
            out += &format!("  {:>5}% {pn:22} {:7.2}%  {:7.2}% {:8.2}% {:7.2}%\n", k as u32 * 10, r[0], r[1], r[2], r[3]);
        }
    }
    out += "\nfailure grows with what the record misses, and no rule of proof makes up for it: a missed act leaves\n";
    out += "its victim's word alone, or nothing if the victim is dead. Missing a tenth of acts already lets the D go\n";
    out += "free in 0.5-1.9% of its strategies. Nothing here is deterred (every strategy of D counts), so what coverage\n";
    out += "buys is that aggression can be stopped: the certainty of detection, not the severity of the response\n";
    out
}


/// A deterrable D (docs/kernel.md §11): the kernel's D tries every strategy, so nothing in the kernel is
/// deterred. Here a D that chooses weighs what an aggression gains it (G, kept if it goes free) against what it
/// costs to act (c) and what it loses if stopped: the gain itself (returned, the just response) and e times the
/// gain more. It aggresses iff p G - (1 - p) e G > c, with p the chance an aggression goes free, measured as the
/// share of D's aggressing strategies that end free. Under R7, e = 0; under liability (R7″, and R15 where it
/// applies) e may be what enforcement cost its victims, if that counts as damage (a premise: their time, the search, the
/// collection), up to that and no more; beyond it, e is a surcharge, consistent only under R7′.
pub fn deterrable(nf: u8, h: usize) -> String {
    let mut out = format!("deterrable D: {nf} functional units + D, h={h}, burden of proof. p: share of D's aggressing strategies\n");
    out += "that end with it free. A D that weighs gain G against an act cost c, and loses e G beyond the gain when\n";
    out += "stopped, is deterred iff p G < c + (1-p) e G. Under R7 (return only, e = 0) that is p < c/G. e needed: the\n";
    out += "loss beyond return, in multiples of G, that deters a D whose act costs nothing, p/(1-p)\n";
    out += &format!("  {:>6} {:16} {:>7}  {:>10}\n", "missed", "proof", "p", "e needed");
    for k in [0u8, 1, 2, 5, 10] {
        for (pn, pr) in [("two testimonies", Proof::Two), ("own sight", Proof::Own)] {
            let r = World::with_nd(nf, 1, Observe::Partial(k), pr, Burden::Burden).run7(h);
            let p = r[5] / 100.0;
            let s = if p >= 1.0 { "none".to_string() } else { format!("{:.3}", p / (1.0 - p)) };
            out += &format!("  {:>5}% {pn:16} {:6.2}%  {:>10}\n", k as u32 * 10, r[5], s);
        }
    }
    out += "\nunder return alone (R7) a D is deterred exactly when the chance it goes free is below what acting costs it,\n";
    out += "relative to the gain: certainty is the only lever. A loss beyond return also deters, and it needn't be a\n";
    out += "surcharge. If what the aggression cost its victims beyond the good itself (their time, the search, the\n";
    out += "collection) counts as damage, liability (R7″) lets them recover it as compensation; the model checks\n";
    out += "compensation only for a destroyed good (#35), so counting these costs is a premise. Recovered, they deter a\n";
    out += "D that acts for free whenever they exceed p/(1-p) of the gain: 0.5-1.9% where a tenth of acts are missed,\n";
    out += "10-145% where all are. So liability with full costs can close the cycle of aggression and bare return,\n";
    out += "cheap for the aggressor and costly for its victims, without severity. Beyond the damage a loss is a\n";
    out += "surcharge: refuted under R7 and R7″, consistent only under R7′ (#35).\n";
    out += "A D with nothing beyond what it took can pay no costs (judgment-proof): for it e is 0 whatever is owed,\n";
    out += "and only certainty deters. What remains against it is incapacitation until it settles (R7‴, #52), which\n";
    out += "stops the next act rather than deterring the first; or, by covenant, a bond or insurance required before\n";
    out += "it may deal (#53). Criminology finds certainty deters more than severity (Nagin 2013); here severity\n";
    out += "beyond the damage is excluded, not weak.\n";
    out
}

/// Revision (issue 006, docs/kernel.md §9.6): when a finding loses its support, the unit stopped on it is
/// restored, and the stop counts as an honest mistake. Testimony of a unit itself stopped on a finding
/// doesn't count. For each rule of proof that relies on testimony: how often an innocent is ever stopped
/// (cascade), how often one is still stopped at the end, and how often a D goes free, without and with
/// revision.
pub fn revision(nf: u8, h: usize) -> String {
    revision_nd(nf, 1, h)
}

/// Revision with `nd` Ds, which may collude. With several Ds the rows where everything is observed are
/// left out: no testimony is needed there, so revision has nothing to undo.
pub fn revision_nd(nf: u8, nd: u8, h: usize) -> String {
    let ds = if nd == 1 { "D".to_string() } else { format!("{nd} Ds") };
    let mut out = format!("revision: {nf} functional units + {ds}, h={h}; share of D's strategies (each innocent stop is a cascade)\n");
    out += &format!("  {:8} {:6} {:8} | {:>8} {:>9} {:>7} | {:>8} {:>9} {:>7}\n", "observe", "proof", "burden", "cascade", "still", "D free", "cascade", "still", "D free");
    out += &format!("  {:24} | {:^26} | {:^26}\n", "", "without revision", "with revision");
    for (on, o) in [("all", Observe::All), ("violent", Observe::Violent), ("private", Observe::Private)] {
        if nd > 1 && on == "all" {
            continue;
        }
        for (pn, p) in [("trust", Proof::Trust), ("two", Proof::Two)] {
            for (bn, b) in [("presume", Burden::Presume), ("burden", Burden::Burden)] {
                let mut row = format!("  {on:8} {pn:6} {bn:8}");
                for revise in [false, true] {
                    let mut w = World::with_nd(nf, nd, o, p, b);
                    w.revise = revise;
                    let r = w.run7(h);
                    row += &format!(" | {:7.2}% {:8.2}% {:6.2}%", r[1], r[6], r[3]);
                }
                out += &row;
                out += "\n";
            }
        }
    }
    out
}

#[cfg(test)]
mod symmetry_tests {
    use super::*;

    /// Merging states under renamings of the functional units changes no share.
    #[test]
    fn symmetry_changes_nothing() {
        for (nf, nd, h) in [(2, 1, 3), (3, 1, 2), (2, 2, 2)] {
            if nd == 2 && h == 2 {
                continue; // too large for a unit test; checked against the published table
            }
            for o in [Observe::All, Observe::Violent, Observe::Private] {
                for p in [Proof::Trust, Proof::Two, Proof::Own] {
                    for b in [Burden::Presume, Burden::Burden] {
                        for revise in [false, true] {
                            let mut w = World::with_nd(nf, nd, o, p, b);
                            w.revise = revise;
                            let on = w.run7(h);
                            w.symmetry = false;
                            let off = w.run7(h);
                            assert_eq!(on, off, "nf={nf} nd={nd} h={h} {o:?} {p:?} {b:?} revise={revise}");
                        }
                    }
                }
            }
        }
    }
}
