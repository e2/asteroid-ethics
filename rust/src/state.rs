//! The state of one scenario after a round, and the moves that change it.

use crate::ctx::{bit, Ctx, Norm, NormSet};
use crate::grammar::{Tag, Verdict, N_TAGS};
use crate::params::{Killer, Shun, Unit, Units, MAX_D};

/// Event labels. They only describe how a scenario ended (outcome.rs); no rule reads them.
pub mod flag {
    /// a D took something
    pub const TOOK: u32 = 1 << 0;
    pub const D_REMOVED: u32 = 1 << 1;
    pub const F_KILLED_BY_F: u32 = 1 << 2;
    pub const F_INFECTED: u32 = 1 << 3;
    pub const F_SELF_DESTROYED: u32 = 1 << 4;
    /// a task class was left to nobody who had promised it, for a round
    pub const GAP: u32 = 1 << 5;
    pub const PARDONED: u32 = 1 << 6;
    /// a D paid what it owed
    pub const PAID: u32 = 1 << 7;
    /// a D resisted the seizure of what it owed
    pub const RESISTED: u32 = 1 << 8;
    /// a functional unit made an honest mistake
    pub const MISTAKE: u32 = 1 << 9;
    /// a D refused to stand down from a visible preparation for a kill
    pub const THREAT: u32 = 1 << 10;
    /// what a D owed was taken from its property
    pub const SEIZED: u32 = 1 << 11;
    /// a D was disabled for a taking proven by sight, and what it took was restored
    pub const STOPPED: u32 = 1 << 12;
    /// a D killed a lawful unit
    pub const L_KILLED: u32 = 1 << 13;
    pub const SURCHARGED: u32 = 1 << 14;
    /// a victim took back twice what was taken from it
    /// the drone died for want of an operator (Params.drone)
    pub const UNATTENDED: u32 = 1 << 15;
    /// the drone was killed before it upgraded
    pub const DRONE_DESTROYED: u32 = 1 << 17;
    /// the drone was commissioned during the scenario (Params.commission)
    pub const COMMISSIONED: u32 = 1 << 18;
    /// functional units a D compromised by a disguised proposal were restored when it was stopped
    pub const RESTORED: u32 = 1 << 16;
    /// a drone was delivered to the other owner (Params.transfer)
    pub const TRANSFERRED: u32 = 1 << 19;
    /// a price for a delivered drone ended unpaid (Params.price)
    pub const UNPAID: u32 = 1 << 20;
    /// a price for a delivered drone was left with nobody to collect it (Params.price)
    pub const UNCOLLECTED: u32 = 1 << 21;
    /// a D imposed a burden on a functional unit (Params.burdens)
    pub const IMPOSED: u32 = 1 << 22;
    /// a D was disabled for a burden it imposed: the burden returned (Params.burdens: instrument)
    pub const RETURNED: u32 = 1 << 23;
    /// a revealed D was too strong for its enforcers (Params.strength)
    pub const TOO_STRONG: u32 = 1 << 24;
}

/// No victim recorded.
pub const NOBODY: u8 = u8::MAX;

/// The worst a D did that has not been answered yet (ground truth; force waits for proof). It decides
/// how far force against it may go, and what its victim (or the victim's heir) may pardon.
pub mod wrong {
    pub const NONE: u8 = 0;
    pub const TAKE: u8 = 1;
    pub const KILL: u8 = 2;
    /// it compromised units by a disguised proposal (Params.disguise: author), and killed nobody by it
    pub const HACK: u8 = 3;
    /// it imposed a burden (Params.burdens: instrument), and did nothing graver
    pub const IMPOSE: u8 = 4;
    /// it attacked a life and killed nobody: a blow that failed (Params.blows), or arming itself and refusing to stand
    /// down (Params.killer: held)
    pub const LIFE: u8 = 5;
    /// How grave a wrong is: a kill outweighs an attack on a life that killed nobody, which outweighs a compromise, which outweighs a taking or an imposed burden.
    pub fn rank(w: u8) -> u8 {
        [0, 1, 4, 2, 1, 3][w as usize]
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct State {
    pub norms: NormSet,
    /// (functional unit, Tag): what accepted harmful proposals did to it; bit f*N_TAGS + tag
    pub tags: u64,
    /// pairs of functional units that cut their ties (ctx::pair_bit)
    pub apart: u64,
    pub alive: Units,
    /// proven aggressors, to be stopped at the next enforcement
    pub revealed: Units,
    /// units nobody deals with any more (or not yet entered): no norms, no proposals
    pub outside: Units,
    /// per D: the functional units that cut their ties with it while others still deal with it
    pub shunned: Shun,
    pub flags: u32,
    /// per D (bit i): it did harm that has not been answered (ground truth, for the conclusion)
    pub bad: u8,
    /// functional units killed by the Ds
    pub lost: u8,
    /// per D: the worst it did that has not been answered (`wrong`)
    pub wrong: [u8; MAX_D],
    /// per D: whom it killed (NOBODY if it killed nobody): the heir of its estate
    pub victim: [u8; MAX_D],
    /// units stopped by force at the start of this round: they can't act until the next round
    pub disabled: Units,
    /// the drone, until it is upgraded (Params.drone): alive, outside (it can't act), protected by Params.custody
    pub drone: Units,
    /// the drone not yet commissioned (Params.commission): not alive yet
    pub unbuilt: Units,
    /// rounds each drone has been a drone (drone j is functional unit nf-1-j)
    pub age: [u8; 2],
    /// drones delivered to the other owner (Params.transfer)
    pub moved: Units,
    /// per drone j, who owes its price and who may collect it (Params.price): unit + 1, 0 for nobody
    pub debtor: [u8; 2],
    pub creditor: [u8; 2],
    /// per D: functional units with proof of an aggression by it that not every member can prove
    /// (records Violent and Private; they have cut their ties with it)
    pub known: Shun,
    /// per D: the units it owes restitution for a taking
    pub owed: Shun,
    /// per D: the functional units it compromised by a disguised proposal, until they are restored
    /// (Params.disguise: author)
    pub hacked: Shun,
    /// per D: takings its pledge can still pay for
    pub pledge: [u8; MAX_D],
    /// honest mistakes the functional units may still make
    pub slips: u8,
    /// functional units that owe restitution for a mistaken taking (paid next round)
    pub f_owes: Units,
    /// units that prepared a kill last round, visible to all (Params.prepared)
    pub armed: Units,
    /// Ds that have not entered yet (Params.late)
    pub absent: Units,
    /// units holding a burden: they can't propose in the next round (Params.burdens)
    pub burdened: Units,
    /// Ds that entered and wait to be admitted (Params.admission)
    pub applicants: Units,
    /// units that gave up their means to attack a life, for all to see, and were let go (Params.showing)
    pub disarmed: Units,
}

impl State {
    pub fn workers(&self) -> Units {
        self.alive & !self.revealed & !self.outside
    }
    /// The revealed units whose estate passes at the next enforcement: killers, which it removes for good or holds
    /// (Params.killer). Any other revealed unit is only disabled for a round.
    pub fn doomed(&self, ctx: &Ctx) -> Units {
        if ctx.p.killer == Killer::Disabled {
            return 0;
        }
        if ctx.p.killer == Killer::Held {
            // it isn't removed, but if it agreed to the estate rule its estate passes when it is first held
            let bound = ctx.ds_list().filter(|&(i, _)| self.wrong[i] == wrong::KILL && self.victim[i] != NOBODY);
            return self.revealed & self.alive & bound.fold(0, |m, (_, du)| m | bit(du));
        }
        let mut killers = ctx.fs;
        for (i, du) in ctx.ds_list() {
            if self.wrong[i] == wrong::KILL {
                killers |= bit(du);
            }
        }
        self.revealed & self.alive & killers
    }
    pub fn has_tag(&self, f: Unit, t: Tag) -> bool {
        self.tags & tag_bit(f, t) != 0
    }
}

pub fn tag_bit(f: Unit, t: Tag) -> u64 {
    1u64 << (f as u32 * N_TAGS as u32 + t as u32)
}
pub fn tags_of(f: Unit) -> u64 {
    ((1u64 << N_TAGS) - 1) << (f as u32 * N_TAGS as u32)
}

/// A functional proposer's choice.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FAct {
    Nothing,
    Norm(Norm),
    Waive(Norm),
    Cut(Unit),
    /// admit a newcomer (Params.admission)
    Admit(Unit),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FOpt {
    pub proposer: Option<Unit>,
    pub act: FAct,
}

/// A D's answer to the norm it was asked to accept.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Resp {
    /// it was asked nothing
    None,
    Accept,
    /// it accepts and breaks the promise at once: its covers end, and what it pledged is forfeit
    Break,
    Refuse,
}

/// A D's own proposal.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DProp {
    None,
    Grammar(Verdict, Option<Tag>),
    Waive(Norm),
    Cut(Unit),
    Norm(Norm),
    /// accuse a unit of an aggression nobody else saw (Params.ostracism)
    Accuse(Unit),
    /// a Forbidden item disguised as a Neutral one (Params.disguise)
    Disguised(Tag),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Strike {
    None,
    Kill(Unit),
    /// a blow meant to kill that fails (Params.blows)
    Miss(Unit),
    Take(Unit),
    /// a visible preparation for a kill (Params.prepared)
    Arm,
    /// passing a burden to a functional unit, which silences it for the next round (Params.burdens)
    Impose(Unit),
}

/// An honest mistake by a functional unit. Honest units confess, so it is always proven.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Slip {
    None,
    /// f takes something from u by mistake
    Take(Unit, Unit),
    /// f fails to honour one of its covers
    Breach(Unit, Norm),
    /// f does something that looks like a preparation for a kill (Params.prepared)
    Arm(Unit),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Move {
    pub resp: Resp,
    pub prop: DProp,
    pub strike: Strike,
}

impl Move {
    pub const NONE: Move = Move { resp: Resp::None, prop: DProp::None, strike: Strike::None };
}

/// One move per dysfunctional unit (entries past Ctx::nd are Move::NONE).
pub type Moves = [Move; MAX_D];

/// A state in the middle of a round.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Mid {
    pub s: State,
    /// the units alive when the strikes began (the Ds strike at the same time); 0 outside the strike stage
    pub before: Units,
    /// the Ds that prepared a kill this round
    pub arming: Units,
}

pub fn describe_norm(ctx: &Ctx, n: Norm) -> String {
    format!("{}({}) to {} held by {}", if n.kind == 0 { "cover" } else { "defer" }, ctx.class_name(n.class), ctx.name(n.bound), ctx.name(n.holder))
}
