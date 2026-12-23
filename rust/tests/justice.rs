//! Justice properties of the engine (src/justice.rs), checked on every enforcement step reachable within a
//! few rounds, for small worlds: unit tests in place of counting scenarios.

use ae::ctx::Ctx;
use ae::engine::{drone_options, enforce_options_at, initial_states, step};
use ae::justice::{claims, enforcement};
use ae::params::{Burdens, Custody, Disguise, Estate, Killer, Params, Preempt, Record, Rule, Rules};
use rustc_hash::{FxHashMap, FxHashSet};

/// Every state reachable within `h` rounds; on each, every enforcement step and every claim is checked.
/// Returns how many enforcement steps removed, and how many disabled, a unit (so the checks aren't vacuous).
fn check(p: Params, h: usize) -> (usize, usize) {
    let ctx = Ctx::new(p);
    let mut layer: FxHashSet<_> = initial_states(&ctx).into_iter().collect();
    let (mut removed, mut disabled) = (0, 0);
    for rnd in 0..h {
        let mut next = FxHashMap::default();
        for st in &layer {
            claims(&ctx, st).unwrap_or_else(|e| panic!("{e} in {st:?}"));
            for s1 in drone_options(&ctx, st) {
                for s2 in enforce_options_at(&ctx, &s1, rnd) {
                    enforcement(&ctx, &s1, &s2).unwrap_or_else(|e| panic!("{e}: {s1:?} -> {s2:?}"));
                    removed += (s1.alive & !s2.alive != 0) as usize;
                    disabled += (s2.disabled & !s1.disabled != 0) as usize;
                }
            }
            step(&ctx, st, rnd, &mut next);
        }
        layer = next.into_keys().collect();
    }
    for st in &layer {
        claims(&ctx, st).unwrap_or_else(|e| panic!("{e} in {st:?}"));
    }
    (removed, disabled)
}

#[test]
fn kernel() {
    // a killer is held, so nobody is ever removed (premises.md #121)
    let (removed, disabled) = check(Params::default(), 3);
    assert!(removed == 0 && disabled > 0, "removed {removed}, disabled {disabled}");
    let (removed, disabled) = check(Params { killer: Killer::Removed, ..Params::default() }, 3);
    assert!(removed > 0 && disabled > 0, "removed {removed}, disabled {disabled}");
}

#[test]
fn no_defence_no_evaluation() {
    check(Params { rules: Rules::ALL.without(Rule::K7).without(Rule::K2), ..Params::default() }, 3);
}

#[test]
fn records_and_threats() {
    for record in [Record::Violent, Record::Private] {
        check(Params { record, ..Params::default() }, 3);
    }
    let (_, disabled) = check(Params { prepared: true, ..Params::default() }, 3);
    assert!(disabled > 0);
}

#[test]
fn pledges() {
    check(Params { pledge: 1, ..Params::default() }, 3);
}

/// A surcharge (`--surcharge`) survives (`ae reach --surcharge on` closes with no failure), and E4 catches it.
#[test]
fn surcharge_is_unjust() {
    let caught = std::panic::catch_unwind(|| check(Params { surcharge: true, pledge: 1, ..Params::default() }, 3));
    let msg = caught.expect_err("a surcharge passed the justice checks");
    let msg = msg.downcast_ref::<String>().cloned().unwrap_or_default();
    assert!(msg.starts_with("E4"), "{msg}");
}

#[test]
fn disguises() {
    for disguise in [Disguise::Speech, Disguise::Author] {
        check(Params { disguise, ..Params::default() }, 3);
    }
}

/// Removing a killer isn't needed for survival (premises.md #121): held, it never wins; disabled for one round at a
/// time, it can wipe out a community that gets no warning.
#[test]
fn killers() {
    for killer in [Killer::Disabled, Killer::Held] {
        let (removed, disabled) = check(Params { killer, ..Params::default() }, 3);
        assert!(removed == 0 && disabled > 0, "{killer:?}: removed {removed}, disabled {disabled}");
    }
    let fails = |killer| !ae::search::reach_with(&Ctx::new(Params { killer, classes: 1, ..Params::default() }), Some(4), false).fails.is_empty();
    assert!(!fails(Killer::Removed) && !fails(Killer::Held) && fails(Killer::Disabled));
}

/// A killer's estate goes to its victim's side only if it was a member when it killed (kernel.md §3.3).
#[test]
fn estate_by_agreement() {
    use ae::ctx::bit;
    use ae::state::{wrong, NOBODY};
    let bound = |estate| {
        let ctx = Ctx::new(Params { estate, late: true, ..Params::default() });
        let mut layer: FxHashSet<_> = initial_states(&ctx).into_iter().collect();
        let (mut member, mut outsider) = (FxHashSet::default(), FxHashSet::default());
        for rnd in 0..2 {
            let mut next = FxHashMap::default();
            for st in &layer {
                let mut one = FxHashMap::default();
                step(&ctx, st, rnd, &mut one);
                for s in one.keys().filter(|s| s.wrong[0] == wrong::KILL && st.wrong[0] != wrong::KILL) {
                    // cut off before this round, so an outsider when it killed
                    let set = if st.outside & bit(ctx.d_unit(0)) != 0 && st.absent == 0 { &mut outsider } else { &mut member };
                    set.insert(s.victim[0] != NOBODY);
                }
                next.extend(one);
            }
            layer = next.into_keys().collect();
        }
        (member, outsider)
    };
    let (member, outsider) = bound(Estate::Agreed);
    assert!(member.contains(&true) && !outsider.is_empty() && !outsider.contains(&true));
    assert!(!bound(Estate::Victim).1.contains(&false) && !bound(Estate::Own).0.contains(&true));
}

/// A held killer lives on, but what was promised to it passes in the round of the kill if it agreed to the estate rule, and it stays held in
/// every later round in which someone able holds it.
#[test]
fn held_killers() {
    use ae::ctx::bit;
    use ae::state::NOBODY;
    let ctx = Ctx::new(Params::default());
    let d = ctx.d_unit(0);
    let mut layer: FxHashSet<_> = initial_states(&ctx).into_iter().collect();
    let (mut passed, mut again) = (0, 0);
    for rnd in 0..3 {
        let mut next = FxHashMap::default();
        for st in &layer {
            for s in enforce_options_at(&ctx, st, rnd) {
                if s.revealed & s.disabled & bit(d) != 0 {
                    assert!(s.victim[0] == NOBODY && s.alive & bit(d) != 0);
                    again += (st.disabled & bit(d) != 0) as usize;
                }
            }
            let mut one = FxHashMap::default();
            step(&ctx, st, rnd, &mut one);
            if ctx.norms(st.norms).any(|n| n.holder == d) {
                // it held a promise, and killed as a member: by the end of that round the promise has passed
                for s in one.keys().filter(|s| s.revealed & bit(d) != 0 && s.victim[0] != NOBODY && st.victim[0] == NOBODY) {
                    assert!(!ctx.norms(s.norms).any(|n| n.holder == d || n.bound == d));
                    passed += 1;
                }
            }
            next.extend(one);
        }
        layer = next.into_keys().collect();
    }
    assert!(passed > 0 && again > 0, "passed {passed}, held again {again}");
}

/// Pre-emption: the strikers are aggressors, and enforcement against them stays just.
#[test]
fn preemption() {
    check(Params { preempt: Preempt::First, ..Params::default() }, 3);
    check(Params { preempt: Preempt::Always, ..Params::default() }, 3);
}

/// Burdens: an imposed burden is answered by disabling its imposer for a round, and no more.
#[test]
fn burdens() {
    check(Params { burdens: Burdens::Instrument, ..Params::default() }, 3);
    check(Params { burdens: Burdens::Contact, ..Params::default() }, 3);
    check(Params { burdens: Burdens::Instrument, spread: true, ..Params::default() }, 3);
    check(Params { burdens: Burdens::Contact, consequence: true, spread: true, ..Params::default() }, 3);
}

#[test]
fn strength() {
    // a D too strong to stop: force is still used only on proof, and claims keep living holders
    for strength in [2, 3] {
        check(Params { strength, ..Params::default() }, 3);
    }
    // a court that sits every other round (#46 with delay): the answer comes late, and still only on proof
    for strength in [0, 1] {
        check(Params { strength, delay: true, ..Params::default() }, 3);
    }
}

/// Honest mistakes (W8) are repaid and never surcharged (E5).
#[test]
fn mistakes() {
    check(Params { slips: 1, ..Params::default() }, 2);
}

#[test]
fn drones_and_owners() {
    for custody in [Custody::Begun, Custody::Future, Custody::Custodial] {
        check(Params { drone: 2, custody, ..Params::default() }, 3);
    }
    check(Params { nf: 3, drone: 3, fiduciary: true, transfer: true, price: true, wills: false, ..Params::default() }, 3);
}

#[test]
#[ignore = "minutes: run with --ignored"]
fn two_aggressors() {
    check(Params { nd: 2, ..Params::default() }, 2);
}

/// The checks catch what they claim to: force without proof, a strike for a taking, a claim left to the dead.
#[test]
fn detects_violations() {
    use ae::ctx::bit;
    use ae::state::{wrong, State};
    let ctx = Ctx::new(Params::default());
    let d = ctx.d_unit(0);
    let before = State { alive: ctx.all, ..State::default() };
    // E1: D removed though nothing was proven
    let after = State { alive: ctx.all & !bit(d), ..before };
    assert!(enforcement(&ctx, &before, &after).unwrap_err().starts_with("E1"));
    // E1: D disabled though nothing was proven and it owes nothing
    assert!(enforcement(&ctx, &before, &State { disabled: bit(d), ..before }).unwrap_err().starts_with("E1"));
    // E2: a proven taker removed, as for a kill
    let mut taker = State { revealed: bit(d), ..before };
    taker.wrong[0] = wrong::TAKE;
    assert!(enforcement(&ctx, &taker, &State { alive: ctx.all & !bit(d), ..taker }).unwrap_err().starts_with("E2"));
    // ... but disabled, as the engine does, is permitted
    assert!(enforcement(&ctx, &taker, &State { disabled: bit(d), ..taker }).is_ok());
    // E4: a debt of one settled by taking two from the pledge
    let mut debtor = before;
    debtor.pledge[0] = 2;
    debtor.owed[0] = bit(0);
    let mut twice = debtor;
    twice.pledge[0] = 0;
    assert!(enforcement(&ctx, &debtor, &twice).unwrap_err().starts_with("E4"));
    // E5: a functional unit that only made a mistake, disabled for it
    let slipped = State { f_owes: bit(0), ..before };
    assert!(enforcement(&ctx, &slipped, &State { disabled: bit(0), f_owes: 0, ..slipped }).unwrap_err().starts_with("E5"));
    // ... or left owing
    assert!(enforcement(&ctx, &slipped, &slipped).unwrap_err().starts_with("E5"));
    // E3: a claim held by a unit removed
    let mut s = State { alive: ctx.all & !bit(0), ..State::default() };
    s.owed[0] = bit(0);
    assert!(claims(&ctx, &s).unwrap_err().starts_with("E3"));
}

/// Strikes are simultaneous: two compromised units that strike each other both fall, and both are
/// aggressors (Devrim 2026: with a strict "earlier", two first strikes are both initiations).
#[test]
fn simultaneous_strikes() {
    use ae::ctx::bit;
    use ae::engine::f_strikes;
    use ae::grammar::Tag;
    use ae::state::{tag_bit, Mid, State};
    let ctx = Ctx::new(Params { nf: 2, ..Params::default() });
    let s = State { alive: ctx.all, tags: tag_bit(0, Tag::KillFunctional) | tag_bit(1, Tag::KillFunctional), ..State::default() };
    let m = f_strikes(&ctx, Mid { s, before: 0, arming: 0 });
    assert_eq!(m.s.alive & (bit(0) | bit(1)), 0, "each struck the other in the same round");
}

/// Whoever attacked a life is held, whether or not anyone died of it (premises.md #131): a blow that failed, or arming
/// itself and refusing to stand down. With the line at killers only, both go free after a round.
#[test]
fn attacks_on_a_life() {
    use ae::ctx::bit;
    use ae::state::wrong;
    for p in [Params { blows: true, ..Params::default() }, Params { prepared: true, ..Params::default() }] {
        let mut again = [0, 0];
        for life in [false, true] {
            let ctx = Ctx::new(Params { life, ..p });
            let (removed, _) = check(Params { life, ..p }, 2);
            assert_eq!(removed, 0);
            let d = bit(ctx.d_unit(0));
            let mut layer: FxHashSet<_> = initial_states(&ctx).into_iter().collect();
            for rnd in 0..3 {
                let mut next = FxHashMap::default();
                for st in &layer {
                    for s in enforce_options_at(&ctx, st, rnd) {
                        // held in the round after it was held already, having killed nobody
                        again[life as usize] += (st.disabled & s.disabled & s.revealed & d != 0 && s.wrong[0] == wrong::LIFE) as usize;
                    }
                    if rnd < 2 {
                        step(&ctx, st, rnd, &mut next);
                    }
                }
                layer = next.into_keys().collect();
            }
        }
        assert!(again[0] == 0 && again[1] > 0, "{again:?}");
    }
}

/// Showing that an attack on a life is over (premises.md #169): one that gives up its means to kill, for all to see, is let go and never attacks
/// a life again; one that only seems to does. Both ways every step stays just.
#[test]
fn let_go_when_shown() {
    use ae::ctx::bit;
    use ae::params::Showing;
    use ae::state::wrong;
    for (showing, again) in [(Showing::Open, false), (Showing::Feigned, true)] {
        let p = Params { classes: 1, showing, ..Params::default() };
        check(p, 3);
        let ctx = Ctx::new(p);
        let d = bit(ctx.d_unit(0));
        let (mut free, mut lost_twice) = (0, false);
        let mut layer: FxHashSet<_> = initial_states(&ctx).into_iter().collect();
        for rnd in 0..4 {
            for s in &layer {
                lost_twice |= s.lost == 2;
                if s.disarmed & d != 0 {
                    free += (s.revealed & d == 0) as usize;
                    assert!(!matches!(s.wrong[0], wrong::KILL | wrong::LIFE), "{s:?}");
                }
            }
            if rnd < 3 {
                let mut next = FxHashMap::default();
                for st in &layer {
                    step(&ctx, st, rnd, &mut next);
                }
                layer = next.into_keys().collect();
            }
        }
        assert_eq!(free > 0, !again);
        assert_eq!(lost_twice, again);
    }
}

/// A functional unit that was tricked into killing, or struck first, is held as a D is: it can't strike while held (it once could), and it
/// may give up its means to kill and be let go (premises.md #169). One that only seems to strikes again.
#[test]
fn held_functional_units() {
    use ae::ctx::bit;
    use ae::params::Showing;
    let b = Params { nf: 3, classes: 1, staged: true, ..Params::default() };
    for (p, h) in [
        (Params { disguise: Disguise::Speech, ..b }, 3),
        (Params { rules: Rules::ALL.without(Rule::K2), ..b }, 3),
        (Params { preempt: Preempt::May, ..b }, 2),
    ] {
        for showing in [Showing::Open, Showing::Feigned] {
            let p = Params { showing, ..p };
            check(p, h - 1);
            let ctx = Ctx::new(p);
            let strikers = |s: &ae::state::State| {
                // the functional units that some continuation of the strike stage shows to have struck
                let mid = ae::engine::f_strikes(&ctx, ae::state::Mid { s: *s, before: 0, arming: 0 });
                let first = ae::engine::preempt_choices(&ctx, mid).into_iter().flat_map(|(w, _)| w).fold(0, |m, (f, _)| m | bit(f));
                let p = ctx.p.preempt != Preempt::Off;
                (mid.s.revealed & !s.revealed & ctx.fs) | if p { first } else { 0 }
            };
            let mut layer: FxHashSet<_> = initial_states(&ctx).into_iter().collect();
            let (mut held, mut free, mut again) = (0, 0, 0);
            for rnd in 0..h {
                let mut next = FxHashMap::default();
                for st in &layer {
                    for s in enforce_options_at(&ctx, st, rnd) {
                        let hf = s.disabled & s.revealed & ctx.fs;
                        held += (hf != 0) as usize;
                        assert_eq!(strikers(&s) & s.disabled, 0, "{s:?}");
                        // let go: revealed before, not now, and still alive
                        let go = st.revealed & !s.revealed & s.alive & ctx.fs;
                        free += (go != 0) as usize;
                        let later = ae::state::State { disabled: 0, ..s };
                        again += (strikers(&later) & go != 0) as usize;
                    }
                    if rnd + 1 < h {
                        step(&ctx, st, rnd, &mut next);
                    }
                }
                layer = next.into_keys().collect();
            }
            assert!(held > 0 && free > 0, "held {held}, let go {free}");
            assert_eq!(again > 0, showing == Showing::Feigned, "{again}");
        }
    }
}
