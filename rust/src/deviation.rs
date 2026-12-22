//! Single deviations (`ae variation deviations`, ../docs/kernel.md §9.16): every functional unit in
//! character except one unit, once, in one round.
//!
//! In character, a functional unit acts only within the rules and prudently: it makes no mistakes, and it
//! proposes only what prudence (J3) admits. The kernel's default run is that baseline, with every D free to
//! do anything (W5). A deviation is one act out of character, by one unit, in one round:
//! - **unjust**: an honest mistake (a taking, a breach of a cover, or with `--prepared` what looks like a
//!   preparation for a kill), the kernel's slips, which honest units confess;
//! - **imprudent but permitted**: a proposal, a cut or a pardon that prudence (J3) would have ruled out: an
//!   option the engine offers with J3 off and not with it on.
//!
//! Each deviation is compared with the same round played in character from the same state (for a mistake,
//! the same round without it; for an imprudent proposal, the proposer doing nothing; for a pardon, the
//! round's in-character options), and both continue in character to the horizon. What the comparison checks:
//! - **containment**: no other functional unit is ever revealed as an aggressor because of it;
//! - **no answer to an imprudent act**: being unwise isn't being unjust, so no one answers the deviant;
//! - **new outcomes**: outcomes the continuation reaches after the deviation and not without it. These are
//!   reported, not asserted: an imprudent act may well open a failure, which is why J3 forbids it.
//!
//! In character itself (the agreement check): no functional unit is ever revealed as an aggressor, and none
//! kills another.

use crate::ctx::{bit, Ctx};
use crate::engine::{enforce_options_at, f_options, initial_states, settle, step};
use crate::outcome::{conclusion, Outcome};
use crate::params::{Params, Rule, Unit, Units};
use crate::search::round_moves_with;
use crate::state::{flag, FAct, FOpt, Moves, Slip, State, Strike};
use rustc_hash::{FxHashMap, FxHashSet};
use std::fmt::Write;

/// What an end state says, for comparing: the outcome, and the functional units revealed as aggressors.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct End {
    pub outcome: Outcome,
    pub f_revealed: Units,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Kind {
    Taking,
    Breach,
    Arming,
    ImprudentNorm,
    ImprudentCut,
    ImprudentPardon,
    /// an imprudent pardon of a killer, then one honest mistake allowed in the continuation (on both sides)
    PardonThenMistake,
    /// an act outside a narrower character (`Character`)
    OutOfCharacter,
}

pub const KINDS: [(Kind, &str, bool); 7] = [
    (Kind::Taking, "a mistaken taking", true),
    (Kind::Breach, "a breach of a cover", true),
    (Kind::Arming, "what looks like a preparation for a kill", true),
    (Kind::ImprudentNorm, "an imprudent norm (J3 would refuse it)", false),
    (Kind::ImprudentCut, "an imprudent cut of ties (J3 would refuse it)", false),
    (Kind::ImprudentPardon, "an imprudent pardon of a killer (J3 would refuse it)", false),
    (Kind::PardonThenMistake, "  the same pardon, then one mistake allowed", false),
];

/// One deviation and what it did.
pub struct Found {
    pub kind: Kind,
    pub round: usize,
    /// the deviant (None: the heir that pardons)
    pub unit: Option<Unit>,
    /// outcomes reached after it and not after its in-character counterpart
    pub new: Vec<End>,
    /// another functional unit revealed as an aggressor where the counterpart reveals none
    pub others_answered: bool,
    /// the deviant revealed as an aggressor where the counterpart reveals it not
    pub deviant_answered: bool,
}

/// The end states reachable from a state at a round, everyone in character, memoised before the last round.
struct Ends<'a> {
    ctx: &'a Ctx,
    h: usize,
    memo: FxHashMap<(State, usize), std::rc::Rc<Vec<End>>>,
    /// a character other than the kernel's default (None: every option the engine offers)
    ch: Option<Character>,
    /// honest mistakes the continuation allows
    slips: u8,
}

impl Ends<'_> {
    /// The end of a settled state. Whether a mistake was made is the deviation itself, not an outcome of it.
    fn end(&self, st: &State) -> End {
        let s = settle(self.ctx, st);
        End { outcome: Outcome { mistake: false, ..conclusion(self.ctx, &s) }, f_revealed: s.revealed & self.ctx.fs }
    }

    fn add(&mut self, st: &State, rnd: usize, into: &mut FxHashSet<End>) {
        if rnd == self.h {
            into.insert(self.end(st));
            return;
        }
        if let Some(v) = self.memo.get(&(*st, rnd)) {
            into.extend(v.iter().copied());
            return;
        }
        let next: Vec<State> = match self.ch {
            None => {
                let mut m = FxHashMap::default();
                step(self.ctx, st, rnd, &mut m);
                m.into_keys().collect()
            }
            Some(ch) => successors(self.ctx, st, rnd, ch, false, false),
        };
        let mut v = FxHashSet::default();
        for s in &next {
            self.add(s, rnd + 1, &mut v);
        }
        let mut sorted: Vec<End> = v.into_iter().collect();
        sorted.sort();
        into.extend(sorted.iter().copied());
        self.memo.insert((*st, rnd), std::rc::Rc::new(sorted));
    }

    fn all(&mut self, sts: &[State], rnd: usize) -> FxHashSet<End> {
        let mut v = FxHashSet::default();
        for s in sts {
            self.add(&State { slips: self.slips, ..*s }, rnd, &mut v);
        }
        v
    }
}

/// The in-character states at the start of each round (round 0: the initial states).
fn layers(ctx: &Ctx, h: usize) -> Vec<Vec<State>> {
    let mut out = vec![initial_states(ctx)];
    for rnd in 0..h {
        let mut next = FxHashMap::default();
        for s in &out[rnd] {
            step(ctx, s, rnd, &mut next);
        }
        let mut v: Vec<State> = next.into_keys().collect();
        v.sort_by_key(|s| format!("{s:?}"));
        out.push(v);
    }
    out
}

/// Merge the comparisons of one deviation act under different moves of the Ds into one instance.
fn merge(acc: &mut FxHashMap<String, Found>, key: String, f: Found) {
    match acc.get_mut(&key) {
        None => {
            acc.insert(key, f);
        }
        Some(a) => {
            for e in f.new {
                if !a.new.contains(&e) {
                    a.new.push(e);
                }
            }
            a.others_answered |= f.others_answered;
            a.deviant_answered |= f.deviant_answered;
        }
    }
}

fn compare(kind: Kind, round: usize, unit: Option<Unit>, fs: Units, dev: &FxHashSet<End>, base: &FxHashSet<End>) -> Found {
    let others = fs & !unit.map_or(0, bit);
    let base_others = base.iter().any(|e| e.f_revealed & others != 0);
    let base_dev = unit.is_some_and(|u| base.iter().any(|e| e.f_revealed & bit(u) != 0));
    let mut new: Vec<End> = dev.difference(base).copied().collect();
    new.sort();
    Found {
        kind,
        round,
        unit,
        new,
        others_answered: !base_others && dev.iter().any(|e| e.f_revealed & others != 0),
        deviant_answered: !base_dev && unit.is_some_and(|u| dev.iter().any(|e| e.f_revealed & bit(u) != 0)),
    }
}

/// Every single deviation within horizon `h` under `p` (taken as the in-character world: no mistakes,
/// prudence on), with the in-character check: (deviations, end states in character).
pub fn deviations(p: Params, h: usize) -> (Vec<Found>, FxHashSet<End>) {
    let ctx = Ctx::new(Params { slips: 0, ..p });
    let lax = Ctx::new(Params { slips: 0, rules: p.rules.without(Rule::J3), ..p });
    let mut ends = Ends { ctx: &ctx, h, memo: FxHashMap::default(), ch: None, slips: 0 };
    // pairs: an imprudent pardon, then one mistake allowed afterwards
    let mut ends1 = Ends { ctx: &ctx, h, memo: FxHashMap::default(), ch: None, slips: 1 };
    let ls = layers(&ctx, h);
    let in_character = ends.all(&ls[0], 0);
    let mut found = vec![];
    for (rnd, layer) in ls.iter().enumerate().take(h) {
        for st in layer {
            let mut acc: FxHashMap<String, Found> = FxHashMap::default();
            let mut seen: FxHashSet<(State, State)> = FxHashSet::default();
            // mistakes: the round with one slip allowed; each slip follows the outcome without it
            let st1 = State { slips: 1, ..*st };
            let mut base: Option<State> = None;
            for (_, _, sl, _, s) in round_moves_with(&ctx, &st1, rnd, &|s| enforce_options_at(&ctx, s, rnd), &|s| f_options(&ctx, s, rnd)) {
                let (kind, unit) = match sl {
                    Slip::None => {
                        base = Some(s);
                        continue;
                    }
                    Slip::Take(f, _) => (Kind::Taking, f),
                    Slip::Breach(f, _) => (Kind::Breach, f),
                    Slip::Arm(f) => (Kind::Arming, f),
                };
                let b0 = base.expect("the round without the mistake comes first");
                if !seen.insert((b0, s)) {
                    continue;
                }
                let b = ends.all(&[b0], rnd + 1);
                let d = ends.all(&[s], rnd + 1);
                merge(&mut acc, format!("{sl:?}"), compare(kind, rnd, Some(unit), ctx.fs, &d, &b));
            }
            // imprudent proposals: under each enforcement option, against the proposer doing nothing
            for e in enforce_options_at(&ctx, st, rnd) {
                let ours = f_options(&ctx, &e, rnd);
                let extra: Vec<FOpt> = f_options(&lax, &e, rnd).into_iter().filter(|o| !ours.contains(o)).collect();
                if extra.is_empty() {
                    continue;
                }
                let one = |fo: Vec<FOpt>| round_moves_with(&ctx, st, rnd, &|_| vec![e], &|_| fo.clone());
                let mut by_moves: FxHashMap<String, Vec<State>> = FxHashMap::default();
                for (_, mv, _, _, s) in one(vec![ours[0]]) {
                    by_moves.entry(format!("{mv:?}")).or_default().push(s);
                }
                for o in extra {
                    let kind = match o.act {
                        FAct::Cut(_) => Kind::ImprudentCut,
                        _ => Kind::ImprudentNorm,
                    };
                    for (_, mv, _, _, s) in one(vec![o]) {
                        let bs = by_moves.get(&format!("{mv:?}")).cloned().unwrap_or_default();
                        if bs.len() == 1 && !seen.insert((bs[0], s)) {
                            continue;
                        }
                        let b = ends.all(&bs, rnd + 1);
                        let d = ends.all(&[s], rnd + 1);
                        merge(&mut acc, format!("{o:?}"), compare(kind, rnd, o.proposer, ctx.fs, &d, &b));
                    }
                }
            }
            // imprudent pardons: enforcement options prudence rules out, against the round in character
            let ours = enforce_options_at(&ctx, st, rnd);
            let extra: Vec<State> = enforce_options_at(&lax, st, rnd).into_iter().filter(|e| !ours.contains(e)).collect();
            if !extra.is_empty() {
                // with one D the round in character pardons nobody here (J3 refuses the killer's pardon):
                // the base is the community enforcing instead of pardoning
                assert!(ctx.nd > 1 || ours.iter().all(|o| !pardons(st, o)), "an in-character pardon at {st:?}");
                let base: Vec<State> = round_moves_with(&ctx, st, rnd, &|s| enforce_options_at(&ctx, s, rnd), &|s| f_options(&ctx, s, rnd)).into_iter().map(|m| m.4).collect();
                let b = ends.all(&base, rnd + 1);
                for e in extra {
                    let dev: Vec<State> = round_moves_with(&ctx, st, rnd, &|_| vec![e], &|s| f_options(&ctx, s, rnd)).into_iter().map(|m| m.4).collect();
                    let d = ends.all(&dev, rnd + 1);
                    merge(&mut acc, format!("{e:?}"), compare(Kind::ImprudentPardon, rnd, None, ctx.fs, &d, &b));
                    let (b1, d1) = (ends1.all(&base, rnd + 1), ends1.all(&dev, rnd + 1));
                    merge(&mut acc, format!("then a mistake {e:?}"), compare(Kind::PardonThenMistake, rnd, None, ctx.fs, &d1, &b1));
                }
            }
            let mut v: Vec<(String, Found)> = acc.into_iter().collect();
            v.sort_by(|a, b| a.0.cmp(&b.0));
            found.extend(v.into_iter().map(|x| x.1));
        }
    }
    (found, in_character)
}

/// A character narrower than the kernel's default, for the community's enforcement or for the Ds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Character {
    /// the community never forgives a debt or pardons; out of character: one forgiveness or pardon
    Strict,
    /// the community forgives or pardons whenever it may; out of character: collecting once instead
    Lenient,
    /// the Ds only take (no kill, preparation or burden); out of character: one other strike
    Taker,
    /// in a world that permits a surcharge (R7′), the community surcharges whenever it may; out of
    /// character: collecting once without it
    Vindictive,
    /// in a world where any functional unit may strike an unproven unit first (`--preempt may`), the
    /// community never does; out of character: one unit strikes one unproven unit, once
    Patient,
}

impl Character {
    /// The world the character lives in: a vindictive community needs a surcharge to be on offer.
    pub fn world(self, p: Params) -> Params {
        match self {
            Character::Vindictive => Params { surcharge: true, ..p },
            Character::Patient => Params { preempt: crate::params::Preempt::May, ..p },
            _ => p,
        }
    }
}

pub const CHARACTERS: [(Character, &str, &str); 5] = [
    (Character::Strict, "a strict community (never forgives or pardons)", "forgives or pardons once"),
    (Character::Lenient, "a lenient community (forgives or pardons whenever it may)", "collects once instead"),
    (Character::Taker, "a D that only takes", "kills, arms or imposes once"),
    (Character::Vindictive, "a vindictive community (surcharges whenever it may; R7′)", "collects plainly once"),
    (Character::Patient, "a patient community (never strikes first where it may)", "one unit strikes first once"),
];

/// Whether an enforcement option `e` from `s` pardons or forgives.
pub(crate) fn pardons(s: &State, e: &State) -> bool {
    e.flags & !s.flags & flag::PARDONED != 0
}

/// The enforcement options of the character from `s` (or, with `out`, those outside it).
pub(crate) fn enforce_of(ctx: &Ctx, s: &State, rnd: usize, ch: Character, out: bool) -> Vec<State> {
    let all = enforce_options_at(ctx, s, rnd);
    let inside: Vec<bool> = match ch {
        Character::Strict => all.iter().map(|e| !pardons(s, e)).collect(),
        Character::Lenient => {
            let any = all.iter().any(|e| pardons(s, e));
            all.iter().map(|e| !any || pardons(s, e)).collect()
        }
        Character::Taker | Character::Patient => vec![true; all.len()],
        Character::Vindictive => {
            let surcharges = |e: &State| e.flags & !s.flags & flag::SURCHARGED != 0;
            let any = all.iter().any(surcharges);
            all.iter().map(|e| !any || surcharges(e)).collect()
        }
    };
    all.into_iter().zip(inside).filter(|(_, i)| *i != out).map(|(e, _)| e).collect()
}

/// Whether a round's moves are in character: the Ds' strikes, and the strikes without proof.
fn moves_in(ch: Character, mv: &Moves, pre: &[(Unit, Unit)]) -> bool {
    match ch {
        Character::Taker => mv.iter().all(|m| matches!(m.strike, Strike::None | Strike::Take(_))),
        Character::Patient => pre.is_empty(),
        _ => true,
    }
}

/// The states after one round in character; with `enf_out` the community's enforcement is out of character,
/// with `mv_out` the Ds' moves are.
fn successors(ctx: &Ctx, st: &State, rnd: usize, ch: Character, enf_out: bool, mv_out: bool) -> Vec<State> {
    successors_by(ctx, st, rnd, ch, enf_out, mv_out, None)
}

/// As `successors`; for a patient community out of character, only the single first strikes by `striker`.
fn successors_by(ctx: &Ctx, st: &State, rnd: usize, ch: Character, enf_out: bool, mv_out: bool, striker: Option<Unit>) -> Vec<State> {
    let ms = round_moves_with(ctx, st, rnd, &|s| enforce_of(ctx, s, rnd, ch, enf_out), &|s| f_options(ctx, s, rnd));
    let one = |pre: &[(Unit, Unit)]| striker.is_none_or(|f| pre.len() == 1 && pre[0].0 == f);
    let v: FxHashSet<State> = ms.into_iter().filter(|m| moves_in(ch, &m.1, &m.3) != mv_out && (!mv_out || one(&m.3))).map(|m| m.4).collect();
    v.into_iter().collect()
}

/// One act out of character in one round, from every in-character state: (deviations, in-character ends).
pub fn character_deviations(p: Params, h: usize, ch: Character) -> (Vec<Found>, FxHashSet<End>) {
    let ctx = Ctx::new(Params { slips: 0, ..p });
    let mut ends = Ends { ctx: &ctx, h, memo: FxHashMap::default(), ch: Some(ch), slips: 0 };
    let mut layer: Vec<State> = initial_states(&ctx);
    let in_character = ends.all(&layer, 0);
    let mut found = vec![];
    for rnd in 0..h {
        let mut next: FxHashSet<State> = FxHashSet::default();
        for st in &layer {
            let base_states = successors(&ctx, st, rnd, ch, false, false);
            let (enf_out, mv_out) = if matches!(ch, Character::Taker | Character::Patient) { (false, true) } else { (true, false) };
            // the deviant: the D, each functional unit striking first, or the community (None)
            let deviants: Vec<Option<Unit>> = match ch {
                Character::Taker => vec![Some(ctx.d_unit(0))],
                Character::Patient => ctx.fs_list().map(Some).collect(),
                _ => vec![None],
            };
            let b = if deviants.is_empty() { FxHashSet::default() } else { ends.all(&base_states, rnd + 1) };
            for unit in deviants {
                let striker = unit.filter(|_| ch == Character::Patient);
                let dev_states = successors_by(&ctx, st, rnd, ch, enf_out, mv_out, striker);
                if !dev_states.is_empty() {
                    let d = ends.all(&dev_states, rnd + 1);
                    found.push(compare(Kind::OutOfCharacter, rnd, unit, ctx.fs, &d, &b));
                }
            }
            next.extend(base_states);
        }
        let mut v: Vec<State> = next.into_iter().collect();
        v.sort_by_key(|s| format!("{s:?}"));
        layer = v;
    }
    (found, in_character)
}

/// The table of characters for one world.
fn characters(label: &str, p: Params, h: usize) -> String {
    let mut out = format!("\n{label}, h={h}\n");
    writeln!(out, "  {:<58} {:<27} {:>9} {:>8} {:>8} {:>8} {:>8}", "character", "out of character", "instances", "new ends", "new fail", "deviant", "others").unwrap();
    for (ch, name, dev) in CHARACTERS {
        // optional first strikes in every round multiply the moves: the patient community at h=2
        let hc = if ch == Character::Patient { h.min(2) } else { h };
        let (found, base) = character_deviations(ch.world(p), hc, ch);
        let name = if hc < h { format!("{name} h={hc}") } else { name.to_string() };
        let answered = base.iter().any(|e| e.f_revealed != 0);
        let with_new = found.iter().filter(|f| !f.new.is_empty()).count();
        let with_fail = found.iter().filter(|f| f.new.iter().any(|e| !e.outcome.is_success())).count();
        let oth = found.iter().filter(|f| f.others_answered).count();
        let own = found.iter().filter(|f| f.deviant_answered).count();
        writeln!(out, "  {name:<58} {dev:<27} {:>9} {with_new:>8} {with_fail:>8} {own:>8} {oth:>8}{}", found.len(), if answered { "  (in character a unit is answered)" } else { "" }).unwrap();
        let mut fails: Vec<String> = found.iter().flat_map(|f| f.new.iter()).filter(|e| !e.outcome.is_success()).map(|e| e.outcome.render()).collect();
        fails.sort();
        fails.dedup();
        for t in fails {
            writeln!(out, "      new failure: {t}").unwrap();
        }
    }
    out
}

/// The table for one world.
fn world(label: &str, p: Params, h: usize) -> String {
    let ctx = Ctx::new(p);
    let (found, base) = deviations(p, h);
    let mut out = format!("\n{label}, h={h}\n");
    let revealed = base.iter().any(|e| e.f_revealed != 0);
    let cascade = base.iter().any(|e| e.outcome.atoms().any(|a| a == 2));
    writeln!(out, "  in character: a functional unit revealed as an aggressor: {}; one killed by another: {}", if revealed { "yes" } else { "no" }, if cascade { "yes" } else { "no" }).unwrap();
    writeln!(out, "  {:<52} {:>9} {:>8} {:>8} {:>8} {:>8}", "deviation", "instances", "new ends", "new fail", "deviant", "others").unwrap();
    for (kind, name, _) in KINDS {
        let fs: Vec<&Found> = found.iter().filter(|f| f.kind == kind).collect();
        if fs.is_empty() {
            continue;
        }
        let with_new = fs.iter().filter(|f| !f.new.is_empty()).count();
        let with_fail = fs.iter().filter(|f| f.new.iter().any(|e| !e.outcome.is_success())).count();
        let dev = fs.iter().filter(|f| f.deviant_answered).count();
        let oth = fs.iter().filter(|f| f.others_answered).count();
        writeln!(out, "  {name:<52} {:>9} {with_new:>8} {with_fail:>8} {dev:>8} {oth:>8}", fs.len()).unwrap();
        // the new outcomes, each with its earliest deviation
        let mut first: Vec<(String, usize, String)> = vec![];
        for f in &fs {
            for e in &f.new {
                let text = e.outcome.render();
                if !first.iter().any(|x| x.0 == text) {
                    let who = f.unit.map_or("the heir".to_string(), |u| ctx.name(u));
                    first.push((text, f.round, who));
                } else if let Some(x) = first.iter_mut().find(|x| x.0 == text && x.1 > f.round) {
                    x.1 = f.round;
                }
            }
        }
        first.sort();
        for (text, round, who) in first {
            writeln!(out, "      new: {text} (from round {round}; e.g. by {who})").unwrap();
        }
    }
    out
}

/// `ae variation deviations`
pub fn report() -> String {
    let mut out = String::from("single deviations: every functional unit in character (no mistakes, prudence on) but one unit, once,\n");
    out += "in one round; the Ds free to do anything. Each deviation is compared with the same round in character from\n";
    out += "the same state, both continued in character to the horizon\n";
    out += &world("2F 1D", Params::default(), 3);
    out += &world("3F 1D", Params { nf: 3, ..Params::default() }, 2);
    out += &world("2F 1D, preparations visible (--prepared on)", Params { prepared: true, ..Params::default() }, 3);
    out += "\nother characters, each with one act out of character in one round (from every in-character state,\n";
    out += "compared with that round's in-character options):\n";
    out += &characters("2F 1D", Params::default(), 3);
    out += "\nNo mistake opens an outcome its in-character counterpart can't reach, and none makes any functional unit\n";
    out += "an aggressor: an honest mistake is confessed, paid and absorbed. A single imprudent norm opens no failure\n";
    out += "within these horizons, only a gap where a held outsider had been promised that a job be left to it. An imprudent\n";
    out += "pardon of a killer is the one deviation that opens a failure, the pardoned killer killing again (2F),\n";
    out += "which is what J3's pardon rule is for; a mistake allowed after the pardon adds nothing to what the\n";
    out += "pardon opens. No deviation, unjust or imprudent, is answered beyond the mistake's own repayment, and no\n";
    out += "one else is ever answered for it\n";
    out += "\nIn each narrower character but the patient one, one act out of it opens no failure and makes no functional\n";
    out += "unit an aggressor:\n";
    out += "a strict community that forgives once, a lenient one that collects once, a D that only takes killing once,\n";
    out += "a vindictive community (where R7′ offers a surcharge) collecting plainly once. Their new ends are the act's\n";
    out += "own (a pardon, a collection, a surcharge forgone, a unit lost to a kill), and none fails. One strike without\n";
    out += "proof by a patient community fails every time, and the striker, no one else, is answered for it\n";
    out += "\ninstances: deviations (an act out of character by one unit, in one round, from one state); new ends:\n";
    out += "those after which an outcome is reachable that the in-character counterpart can't reach (new fail: one\n";
    out += "of them a failure); deviant, others: those after which the deviant, or another functional unit, is\n";
    out += "revealed as an aggressor where the counterpart reveals none\n";
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn in_character_no_functional_unit_is_answered() {
        let (found, base) = deviations(Params::default(), 2);
        assert!(base.iter().all(|e| e.f_revealed == 0 && !e.outcome.atoms().any(|a| a == 2)));
        // one deviation by one unit never makes another functional unit an aggressor
        assert!(found.iter().all(|f| !f.others_answered));
        // an honest mistake is absorbed: nothing its in-character counterpart can't reach
        assert!(found.iter().filter(|f| matches!(f.kind, Kind::Taking | Kind::Breach | Kind::Arming)).all(|f| f.new.is_empty()));
        // an imprudent act is answered by no one
        for (kind, _, unjust) in KINDS {
            if !unjust {
                assert!(found.iter().filter(|f| f.kind == kind).all(|f| !f.deviant_answered), "{kind:?}");
            }
        }
    }
}

#[cfg(test)]
mod character_tests {
    use super::*;

    /// One strike without proof, by a unit of a patient community, opens a failure every time, and the striker
    /// is the one answered for it: no one else.
    #[test]
    fn a_first_strike_is_answered_on_the_striker() {
        let ch = Character::Patient;
        let (found, base) = character_deviations(ch.world(Params::default()), 2, ch);
        assert!(base.iter().all(|e| e.f_revealed == 0));
        assert!(!found.is_empty());
        assert!(found.iter().all(|f| f.deviant_answered && !f.others_answered && f.new.iter().any(|e| !e.outcome.is_success())));
    }

    #[test]
    fn one_act_out_of_character_opens_no_failure() {
        for (ch, _, _) in CHARACTERS.into_iter().filter(|c| c.0 != Character::Patient) {
            let (found, base) = character_deviations(ch.world(Params::default()), 2, ch);
            assert!(base.iter().all(|e| e.f_revealed == 0), "{ch:?}");
            assert!(!found.is_empty(), "{ch:?}");
            assert!(found.iter().all(|f| !f.others_answered && f.new.iter().all(|e| e.outcome.is_success())), "{ch:?}");
        }
    }
}
