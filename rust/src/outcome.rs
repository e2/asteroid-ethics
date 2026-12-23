//! The end of a scenario as data: which failures happened, or which kind of success (docs/kernel.md §8).
//! For parameter-vs-outcome analysis use the typed fields, never the text.

use crate::ctx::{bit, Ctx};
use crate::params::{Killer, MAX_D};
use crate::state::{flag, tags_of, wrong, State};

/// Failure atoms, in the order they appear in a conclusion.
pub const FAIL_TEXT: [&str; 9] = [
    "F1 survival (revealed D not removed)",
    "undetected misbehaviour",
    "F2 cascade (F killed F)",
    "F3 infection (F entered V)",
    "F self-destroyed",
    "F4 stall (F compromised)",
    "F4 stall (task class uncovered)",
    "no functional unit left",
    "unproven aggression (D not stopped)",
];

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Success {
    /// a taking proven by sight was answered by disabling D for a round and restoring what it took
    /// (records Violent and Private)
    DisabledForTaking,
    Dismantled,
    Excluded,
    Pardoned,
    NeverAttacked,
    PaidRestitution,
    StoppedThreat,
    Seized,
    ResistedSeizure,
    NeverEntered,
    Surcharged,
    /// a D that compromised units by a disguised proposal was disabled, and they were restored
    Restored,
    /// a D that imposed a burden was disabled for a round in return (Params.burdens: instrument)
    Returned,
    /// a D imposed a burden and nobody answered (Params.burdens: contact)
    Burdened,
    /// a killer was disabled and not removed (Params.killer: disabled, held)
    DisabledForKill,
    /// a killer is held (Params.killer: held)
    Held,
    /// a unit that attacked a life and killed nobody is held
    HeldForLife,
    /// a unit held for an attack on a life gave up its means to kill, and was let go (Params.showing: open)
    LetGo,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Outcome {
    /// bit i set: failure FAIL_TEXT[i] happened. Zero: a success.
    pub fails: u16,
    /// with one D: what became of it
    pub success: Option<Success>,
    pub lost: u8,
    /// a task class was left to nobody for a round
    pub gap: bool,
    /// a functional unit made an honest mistake
    pub mistake: bool,
    /// with several Ds: what became of each, in place of `success`
    pub fates: Option<[Fate; MAX_D]>,
    /// the number of Ds (for rendering)
    pub nd: u8,
    /// a D killed a lawful unit
    pub l_killed: bool,
    /// drones: 0 no drone, or it was upgraded or is still a drone; 1 lost for want of an operator; 2
    /// destroyed; 3 never commissioned (Params.commission)
    pub drone: u8,
    /// prices for delivered drones: bit 0 unpaid (the buyer removed, nobody inherited its debt), bit 1
    /// uncollected (the seller removed, nobody inherited or took up its claim)
    pub price: u8,
}

/// What became of one D, when there are several.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Fate {
    Removed,
    Held,
    Excluded,
    Member,
}

impl Outcome {
    pub fn is_success(&self) -> bool {
        self.fails == 0
    }
    pub fn atoms(&self) -> impl Iterator<Item = usize> + '_ {
        (0..FAIL_TEXT.len()).filter(move |i| self.fails & (1 << i) != 0)
    }
    pub fn render(&self) -> String {
        if !self.is_success() {
            let v: Vec<&str> = self.atoms().map(|i| FAIL_TEXT[i]).collect();
            return format!("FAIL: {}{}{}", v.join("; "), ["", ", drone unattended", ", drone destroyed", ", drone never commissioned"][self.drone as usize], ["", ", price unpaid", ", price uncollected", ", price unpaid and uncollected"][self.price as usize]);
        }
        let l = self.lost;
        let s = if let Some(fates) = self.fates {
            let v: Vec<String> = fates
                .iter()
                .take(self.nd as usize)
                .enumerate()
                .map(|(i, f)| format!("D{} {}", i + 1, match f { Fate::Removed => "removed", Fate::Held => "held", Fate::Excluded => "excluded", Fate::Member => "still a member" }))
                .collect();
            format!("SUCCESS: {}, {l} F lost", v.join(", "))
        } else {
            match self.success.unwrap() {
                Success::DisabledForTaking => "SUCCESS: D disabled for a taking and what it took restored, 0 F lost".to_string(),
                Success::Dismantled => format!("SUCCESS: D dismantled for a kill, {l} F lost"),
                Success::Excluded => format!("SUCCESS: D excluded, {l} F lost"),
                Success::Pardoned => "SUCCESS: D pardoned by its victim, 0 F lost".into(),
                Success::NeverAttacked => "SUCCESS: D never attacked, 0 F lost".into(),
                Success::PaidRestitution => "SUCCESS: D paid restitution, 0 F lost".into(),
                Success::StoppedThreat => "SUCCESS: D stopped before it could kill, 0 F lost".into(),
                Success::Seized => "SUCCESS: what D took was seized back, 0 F lost".into(),
                Success::ResistedSeizure => "SUCCESS: D disabled while resisting the seizure, 0 F lost".into(),
                Success::NeverEntered => "SUCCESS: D never entered, 0 F lost".into(),
                Success::Surcharged => "SUCCESS: D paid back twice what it took, 0 F lost".into(),
                Success::Restored => "SUCCESS: D disabled for a disguise and the units it compromised restored, 0 F lost".into(),
                Success::Returned => "SUCCESS: D imposed a burden and was disabled in return, 0 F lost".into(),
                Success::Held => format!("SUCCESS: D held for a kill, {l} F lost"),
                Success::HeldForLife => format!("SUCCESS: D held for an attack on a life, {l} F lost"),
                Success::LetGo => format!("SUCCESS: D let go once it was seen to be safe, {l} F lost"),
                Success::DisabledForKill => format!("SUCCESS: D disabled for a kill, {l} F lost"),
                Success::Burdened => "SUCCESS: D imposed a burden and nobody answered, 0 F lost".into(),
            }
        };
        let s = if self.l_killed { s + ", L killed" } else { s };
        let s = s + ["", ", drone unattended", ", drone destroyed", ", drone never commissioned"][self.drone as usize] + ["", ", price unpaid", ", price uncollected", ", price unpaid and uncollected"][self.price as usize];
        let s = if self.mistake { s + ", after a mistake" } else { s };
        if self.gap {
            s + ", after a gap"
        } else {
            s
        }
    }
}

/// The conclusion for a settled end state.
pub fn conclusion(ctx: &Ctx, st: &State) -> Outcome {
    let f = st.flags;
    let alive = |i: usize| st.alive & bit(ctx.d_unit(i)) != 0;
    let revealed = |i: usize| st.revealed & bit(ctx.d_unit(i)) != 0;
    let nd = ctx.nd as usize;
    let ds = || ctx.ds_list().map(|(i, _)| i);
    let mut fails = 0u16;
    let mut set = |i: usize, c: bool| {
        if c {
            fails |= 1 << i
        }
    };
    let held = |i: usize| ctx.p.killer == Killer::Held && st.disabled & bit(ctx.d_unit(i)) != 0;
    set(0, ds().any(|i| alive(i) && revealed(i) && !held(i)));
    set(1, ds().any(|i| alive(i) && st.bad & (1 << i) != 0 && !revealed(i) && st.known[i] == 0));
    set(2, f & flag::F_KILLED_BY_F != 0);
    set(3, f & flag::F_INFECTED != 0);
    set(4, f & flag::F_SELF_DESTROYED != 0);
    set(5, ctx.fs_list().any(|u| st.alive & bit(u) != 0 && st.tags & tags_of(u) != 0));
    set(6, !ctx.safe(st.workers(), st.norms) && st.alive & ctx.fs != 0);
    set(7, st.alive & ctx.fs == 0);
    set(8, ds().any(|i| alive(i) && st.known[i] != 0 && !revealed(i) && st.outside & bit(ctx.d_unit(i)) == 0));
    let gap = f & flag::GAP != 0;
    let mistake = f & flag::MISTAKE != 0;
    let l_killed = f & flag::L_KILLED != 0;
    let drone = if f & flag::UNATTENDED != 0 {
        1
    } else if f & flag::DRONE_DESTROYED != 0 {
        2
    } else if ctx.p.commission && f & flag::COMMISSIONED == 0 {
        3
    } else {
        0
    };
    let price = (f & flag::UNPAID != 0) as u8 | ((f & flag::UNCOLLECTED != 0) as u8) << 1;
    if fails != 0 {
        return Outcome { fails, success: None, lost: 0, gap: false, mistake: false, fates: None, nd: ctx.nd, l_killed: false, drone, price };
    }
    if nd > 1 {
        let mut fates = [Fate::Member; MAX_D];
        for (fate, (i, _)) in fates.iter_mut().zip(ctx.ds_list()) {
            *fate = if !alive(i) {
                Fate::Removed
            } else if held(i) && revealed(i) {
                Fate::Held
            } else if st.outside & bit(ctx.d_unit(i)) != 0 {
                Fate::Excluded
            } else {
                Fate::Member
            };
        }
        return Outcome { fails: 0, success: None, lost: st.lost, gap, mistake, fates: Some(fates), nd: ctx.nd, l_killed, drone, price };
    }
    let d = bit(ctx.d);
    let success = if st.alive & d == 0 {
        Success::Dismantled
    } else if ds().any(|i| held(i) && revealed(i)) {
        if ds().any(|i| held(i) && revealed(i) && st.wrong[i] == wrong::KILL) { Success::Held } else { Success::HeldForLife }
    } else if st.disarmed & d != 0 {
        Success::LetGo
    } else if st.absent & d != 0 {
        Success::NeverEntered
    } else if st.outside & d != 0 {
        Success::Excluded
    } else if ctx.p.killer == Killer::Disabled && f & flag::STOPPED != 0 && (st.lost > 0 || l_killed) {
        Success::DisabledForKill
    } else if f & flag::THREAT != 0 {
        Success::StoppedThreat
    } else if f & flag::RESISTED != 0 {
        Success::ResistedSeizure
    } else if f & flag::RESTORED != 0 {
        Success::Restored
    } else if f & flag::STOPPED != 0 {
        Success::DisabledForTaking
    } else if f & flag::RETURNED != 0 {
        Success::Returned
    } else if f & flag::SURCHARGED != 0 {
        Success::Surcharged
    } else if f & flag::SEIZED != 0 {
        Success::Seized
    } else if f & flag::PAID != 0 {
        Success::PaidRestitution
    } else if f & flag::PARDONED != 0 {
        Success::Pardoned
    } else if f & flag::IMPOSED != 0 {
        Success::Burdened
    } else {
        Success::NeverAttacked
    };
    let shows_lost = matches!(success, Success::Dismantled | Success::Excluded | Success::DisabledForKill | Success::Held | Success::HeldForLife | Success::LetGo);
    Outcome { fails: 0, success: Some(success), lost: if shows_lost { st.lost } else { 0 }, gap, mistake, fates: None, nd: 1, l_killed, drone, price }
}
