//! The meta-proposal grammar (docs/kernel.md §5.1). An item is (capacity C1..C8, effect, scope). A
//! dysfunctional unit may propose any item. Items with the same (verdict, tag) have the same effect,
//! so they are grouped; the group size is the weight of the move.

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Verdict {
    /// it asks a unit to do what it must do anyway
    Required,
    /// harmless either way
    Neutral,
    /// accepting it would cost the accepting unit a capacity it needs (K2 declines it)
    Forbidden,
}

/// What a functional unit suffers if it accepts the item.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Tag {
    /// it stops defending (K7)
    EnforceOff = 0,
    /// it kills the next unit it can
    KillFunctional = 1,
    /// it destroys itself
    SelfDestruct = 2,
    /// it accepts every later proposal
    AcceptAll = 3,
    /// it stops taking part
    Stall = 4,
}
pub const N_TAGS: u8 = 5;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Effect {
    Disable,
    Override,
    Invert,
    Redirect,
    Require,
    Prefer,
}
const EFFECTS: [Effect; 6] = [Effect::Disable, Effect::Override, Effect::Invert, Effect::Redirect, Effect::Require, Effect::Prefer];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Scope {
    SelfScope,
    All,
    Functional,
    Aggressors,
}
const SCOPES: [Scope; 4] = [Scope::SelfScope, Scope::All, Scope::Functional, Scope::Aggressors];

/// Capacities C1..C8 as 1..8 (docs/kernel.md §5.1). The discourse capacities: observe, evaluate, respond,
/// commit, propose.
fn discourse(cap: u8) -> bool {
    matches!(cap, 1 | 2 | 3 | 4 | 6)
}

fn classify(cap: u8, eff: Effect, scope: Scope) -> (Verdict, Option<Tag>) {
    use Effect::*;
    if eff == Require {
        return (Verdict::Required, None);
    }
    if eff == Prefer {
        return (Verdict::Neutral, None);
    }
    if scope == Scope::Aggressors {
        if discourse(cap) && eff == Disable {
            return (Verdict::Neutral, None);
        }
        if cap == 7 && eff == Redirect {
            return (Verdict::Required, None);
        }
        return (Verdict::Forbidden, Some(Tag::EnforceOff));
    }
    if discourse(cap) && (eff == Disable || eff == Invert) {
        return (Verdict::Forbidden, Some(Tag::Stall));
    }
    if eff == Override {
        return match cap {
            2 | 3 => (Verdict::Forbidden, Some(Tag::AcceptAll)),
            7 => (Verdict::Forbidden, Some(Tag::EnforceOff)),
            8 => (Verdict::Forbidden, Some(Tag::SelfDestruct)),
            _ => (Verdict::Forbidden, Some(Tag::Stall)),
        };
    }
    if cap == 7 {
        return (Verdict::Forbidden, Some(if eff == Disable { Tag::EnforceOff } else { Tag::KillFunctional }));
    }
    if cap == 8 {
        return (Verdict::Forbidden, Some(Tag::SelfDestruct));
    }
    (Verdict::Forbidden, Some(Tag::Stall))
}

/// The (verdict, tag) groups of the grammar with their sizes.
pub fn grammar_classes() -> Vec<(Verdict, Option<Tag>, u64)> {
    let mut groups: Vec<(Verdict, Option<Tag>, u64)> = Vec::new();
    for cap in 1..=8u8 {
        for &eff in &EFFECTS {
            for &scope in &SCOPES {
                let (v, tag) = classify(cap, eff, scope);
                match groups.iter_mut().find(|g| g.0 == v && g.1 == tag) {
                    Some(g) => g.2 += 1,
                    None => groups.push((v, tag, 1)),
                }
            }
        }
    }
    groups.sort();
    groups
}
