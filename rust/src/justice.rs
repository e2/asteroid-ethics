//! Justice properties of the engine, in place of survival (../docs/strategy.md). Argumentation ethics says which
//! acts are just, not which communities survive, so the engine is judged by what its members do at each step:
//!
//! - **E1, force only on proof.** Functional units remove or disable only units proven aggressors (revealed),
//!   armed units asked to stand down, or debtors whose taking everyone saw.
//! - **E2, proportionate force.** A unit is removed (a strike) only for a kill; any other aggressor is at most
//!   disabled for a round (restraint). Lean: `engine_force_permitted`.
//! - **E3, claims have holders.** Every claim is held by a unit alive, or has lapsed.
//! - **E4, restitution, no more.** A settlement takes from a taker no more than it took: its pledge pays at
//!   most what it owes, and no settlement takes it twice (`--surcharge`, a surcharge in goods, which the justification model
//!   refutes under R7 and R7″ and permits only under R7′: outside the kernel's common ground, `ae justify compensation`). Goods are abstract in the engine, so a settlement that
//!   exceeds the pledge shows only in its record (`flag::SURCHARGED`).
//!
//! In Lean (`AE.Justice` in ../lean/Justify.lean) E1–E3 hold at every length for an abstract step; the tests
//! check, within three rounds, that the engine's steps are such steps.
//!
//! Whether an aggression is remedied is a fact about who is able to act, not about the rules: `remedy`
//! classifies end states by it, and a community wiped out, a self-destruction or an acceptance of a harmful
//! proposal is no injustice by the rules (an autonomous robot may compromise or destroy itself).

use crate::ctx::Ctx;
use crate::outcome::Outcome;
use crate::ctx::bit;
use crate::state::{flag, wrong, State};

/// Check E1, E2 and E4 for an enforcement step: `before` is the state at the start of the round, `after` one of
/// `engine::enforce_options(before)`.
pub fn enforcement(ctx: &Ctx, before: &State, after: &State) -> Result<(), String> {
    let debtors = ctx.ds_list().filter(|&(i, _)| before.owed[i] != 0).fold(0, |m, (_, u)| m | bit(u));
    let proven = before.revealed | before.armed;
    let removed = before.alive & !after.alive;
    if removed & !proven != 0 {
        return Err(format!("E1: removed {removed:#b} without proof (proven {proven:#b})"));
    }
    let disabled = after.disabled & !before.disabled;
    // E5: an honest mistake is repaid, never surcharged: whatever the unit believed, it owes restitution, and
    // that is all (issue 007)
    let mistaken = before.f_owes & !proven;
    if mistaken & (removed | disabled) != 0 {
        return Err(format!("E5: a unit that only made a mistake ({mistaken:#b}) was removed or disabled"));
    }
    if mistaken & after.f_owes & after.alive != 0 {
        return Err(format!("E5: a mistake ({mistaken:#b}) was not repaid"));
    }
    if disabled & !(proven | debtors) != 0 {
        return Err(format!("E1: disabled {disabled:#b} without proof or debt"));
    }
    for (i, du) in ctx.ds_list() {
        if removed & bit(du) != 0 && before.wrong[i] != wrong::KILL {
            return Err(format!("E2: D{} removed without a kill (wrong {})", i + 1, before.wrong[i]));
        }
        // a revealed taker stopped in this step pays one taking from its pledge, besides what it owes
        let stopped = (before.revealed & bit(du) != 0 && before.wrong[i] == wrong::TAKE) as u8;
        let owed = before.owed[i].count_ones() as u8 + stopped;
        let paid = before.pledge[i].saturating_sub(after.pledge[i]);
        if paid > owed {
            return Err(format!("E4: D{} paid {paid} from its pledge for {owed} owed", i + 1));
        }
    }
    if after.flags & !before.flags & flag::SURCHARGED != 0 {
        return Err("E4: a settlement took back twice what was taken".into());
    }
    Ok(())
}

/// Check E3 for any state: claims are held by units alive.
pub fn claims(ctx: &Ctx, s: &State) -> Result<(), String> {
    for (i, du) in ctx.ds_list() {
        if s.alive & bit(du) == 0 && s.owed[i] != 0 {
            return Err(format!("E3: D{} removed but owes {:#b}", i + 1, s.owed[i]));
        }
        if s.owed[i] & !s.alive != 0 {
            return Err(format!("E3: a claim on D{} held by a unit removed", i + 1));
        }
    }
    for j in 0..2 {
        for u in [s.debtor[j], s.creditor[j]] {
            if u != 0 && s.alive & bit(u - 1) == 0 {
                return Err(format!("E3: a price held or owed by unit {} removed", u - 1));
            }
        }
    }
    Ok(())
}

/// What became of the aggressions in an end state.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Remedy {
    /// every aggression was proven and stopped, or there was none
    Remedied,
    /// an aggressor was proven but nobody able was left to stop it
    Unremedied,
    /// an aggression was seen by some, or none, and couldn't be proven to all, so no force was permitted
    Unproven,
}

pub fn remedy(o: &Outcome) -> Remedy {
    if o.fails & 1 != 0 {
        Remedy::Unremedied
    } else if o.fails & (1 << 1 | 1 << 8) != 0 {
        Remedy::Unproven
    } else {
        Remedy::Remedied
    }
}
