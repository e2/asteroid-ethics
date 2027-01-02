//! The premises of the small model (../../../../docs/core.md), each in one place: its number, its name, its lines in the ledger, and what it says of a case in the table of things and in that of conduct.
//! `ae justify core` puts them side by side; `ae justify core R31` lists what rests on a premise. How to change one is in ../../../../docs/tests.md.
//!
//! A sentence says yes, no, or nothing of a case (`None`). Whatever two of them disagree on is a contradiction; whatever they say and a table denies is one between the premises and the rules.

use super::*;

/// What a sentence takes in, for the checks that leave one clause out. `kinds`: that no loss which goods can't make up for is put on anybody to spare a lesser one (#167). `parts`: where somebody goes without whatever is done, nobody bears what only the other had a part in (#406); if neither had, title decides (#455).
#[derive(Clone, Copy)]
pub(super) struct Clauses { pub kinds: bool, pub parts: bool }

/// The sentences as they stand.
pub(super) const NOW: Clauses = Clauses { kinds: true, parts: true };

type Says<T> = fn(&T, Clauses) -> Option<bool>;

pub(super) struct Premise {
    pub n: u32,
    pub name: &'static str,
    /// Its lines in docs/premises.md, as docs/core.md has them.
    pub ledger: &'static str,
    /// Where Lean's proofs assume it: a definition or a theorem in lean/Justify.lean, and the words there. A test fails if these change, so that the function here is looked at again.
    pub lean: &'static [(&'static str, &'static str)],
    pub of_things: Says<Thing>,
    pub of_conduct: Says<Facts>,
}

fn silent<T>(_: &T, _: Clauses) -> Option<bool> {
    None
}

/// To change a premise, change its function here. The two that say nothing of a single case are about a whole rule, and are asked where rules are gone through.
pub(super) const PREMISES: [Premise; 11] = [
    Premise {
        n: 1, name: "Being heard", ledger: "R33, R18",
        lean: &[("theorem no_lawful_keeper", "(p1 : ∀ a, silenced_by a → ¬ lawful a)")],
        of_things: heard_things, of_conduct: heard_conduct,
    },
    Premise {
        n: 2, name: "Only what tells against it", ledger: "R37",
        lean: &[("theorem a_refusal_ends_nothing", "(p2 : ∀ s s', loss s = loss s' → (ends s ↔ ends s'))"), ("theorem title_from_grounds", "(r37 : ∀ A h x, L A h x ↔ ok (against h x))")],
        of_things: against_things, of_conduct: against_conduct,
    },
    Premise {
        n: 3, name: "Let me finish", ledger: "R17, R19",
        lean: &[("theorem title_from_grounds", "(f : Finishes L)"), ("def Finishes (L : Law R C)", "∀ (A : R → Prop) h x, A x → L A h x → ∀ l, E.quit x ∉ l → ∀ y, L A (l ++ .use x :: h) y ↔ y = x"), ("theorem finishing_rests", "(p3 : ∀ a b, against a b → ¬ may a b)")],
        of_things: finish_things, of_conduct: finish_conduct,
    },
    Premise {
        n: 4, name: "Arguing finds, it doesn't make", ledger: "R23",
        lean: &[("theorem title_from_grounds", "(b : Blind L)"), ("def Blind (L : Law R C)", "∀ (A B : R → Prop) h y, L A h y ↔ L B h y")],
        of_things: silent, of_conduct: silent,
    },
    Premise {
        n: 5, name: "No right from a wrong", ledger: "R21",
        lean: &[("theorem title_from_grounds", "(wrong : ∀ A h x, ¬ L A h x → ∀ y, L A (.use x :: h) y ↔ L A h y)"), ("theorem no_gain_is_enough", "(no_gain : ∀ h x, ¬ L h x → L (use x :: h) x → L h x)")],
        of_things: wrong_things, of_conduct: wrong_conduct,
    },
    Premise {
        n: 6, name: "Letting go", ledger: "R5",
        lean: &[("theorem title_from_grounds", "(back : ∀ h l x, (∀ y, L A h y) → E.quit x ∉ l → ∀ y, L A (.quit x :: (l ++ .use x :: h)) y ↔ L A ((rest l).map .happens ++ h) y)"), ("def R5 (c : Change)", "¬ (c.worse = true ∧ c.whose = .another)")],
        of_things: letting_go_things, of_conduct: silent,
    },
    Premise {
        n: 7, name: "What others can tell", ledger: "R25",
        lean: &[("theorem only_it_knows", "(told : ∀ w v, look w = look v → (verdict w ↔ verdict v))"), ("def R25 (c : Change)", "c.told = true")],
        of_things: tell_things, of_conduct: tell_conduct,
    },
    Premise {
        n: 8, name: "Acts, not circumstances", ledger: "R31",
        lean: &[("def R31 (c : Change)", "c.whose ≠ .nobody")],
        of_things: silent, of_conduct: acts_conduct,
    },
    Premise {
        n: 9, name: "No blame for what can't be done", ledger: "R20",
        lean: &[("def Faulted {L R : Type}", "∃ l', (∀ x, serves l x → serves l' x) ∧ ∃ x, serves l' x ∧ ¬ serves l x")],
        of_things: silent, of_conduct: silent,
    },
    Premise {
        n: 10, name: "The least that is enough", ledger: "R28",
        lean: &[("def Least (avail : List Opt)", "o ∈ avail ∧ o.stops = true ∧ ∀ o' ∈ avail, o'.stops = true → o.spill ≤ o'.spill")],
        of_things: least_things, of_conduct: least_conduct,
    },
    Premise {
        n: 11, name: "Whoever made the doubt bears it", ledger: "R15",
        lean: &[("structure Standard (could g made", "answer : (∀ w, could w → g w ∨ made w) → (∃ w, could w ∧ g w) → P")],
        of_things: silent, of_conduct: doubt_conduct,
    },
];

/// Six that the small model leaves out, since they follow from the eleven (R24) or are another way to the same (R7, R27, R30, R35). R38 is no premise of the model any more (#554); it stays here since its rule still agrees with the eleven. They are said in their own words and asked beside the eleven, which they may not contradict.
pub(super) const MORE: [Premise; 6] = [
    Premise {
        n: 12, name: "The exemption", ledger: "R7",
        lean: &[("def PassesNow (g : List Nat → Nat)", "∀ ks, g ks ≤ defence ks")],
        of_things: silent, of_conduct: exempt_conduct,
    },
    Premise {
        n: 13, name: "Going on", ledger: "R24",
        lean: &[("def Acts (L : Law R)", "∀ h x, AE.holder h ≠ some x → L h x → ∀ len y, L (List.replicate (len + 1) (some x) ++ h) y ↔ y = x")],
        of_things: going_on_things, of_conduct: silent,
    },
    Premise {
        n: 14, name: "The answer that counts", ledger: "R35",
        lean: &[("theorem title_only", "Answered (fun g => g = Stops L) L"), ("def Stops (L : List (Ev R)", "∃ y, y ≠ x ∧ Began L h y")],
        of_things: answer_things, of_conduct: answer_conduct,
    },
    Premise {
        n: 15, name: "A norm can be found", ledger: "R38",
        lean: &[("theorem binds_all", "(found : ∀ p, binds p → Heard may finds p)")],
        of_things: found_things, of_conduct: found_conduct,
    },
    Premise {
        n: 16, name: "It yields only to security", ledger: "R27",
        lean: &[("def Public (L : Law R)", "∀ h y, A h y → (∀ z, L h z → z = y) → L h y")],
        of_things: yields_things, of_conduct: yields_conduct,
    },
    Premise {
        n: 17, name: "No idle prohibition", ledger: "R30",
        lean: &[("def Tight (L : Law R)", "Rest L ∧ ∀ M : Law R, Rest M → (∀ h y, L h y → M h y) → ∀ h y, M h y → L h y")],
        of_things: idle_things, of_conduct: idle_conduct,
    },
];

/// One that speaks of drones only. The small model leaves them out, so it is asked beside the table on conduct (#248) and not beside the eleven, and lean/Core.lean doesn't have it.
pub(super) const OF_DRONES: Premise = Premise {
    n: 18, name: "Prevention", ledger: "R8",
    lean: &[("def preventsAt (k d : Nat)", "k ≤ d"), ("theorem prevention_shield (k : Nat)", "¬ preventsAt k m")],
    of_things: silent, of_conduct: prevents_conduct,
};

/// One that is about a whole rule, and says nothing of a single case: P5 of the papers. The function is `by_one_measure`, asked of every rule on losses (#325) and of the table of things (#506).
pub(super) const OF_RULES: Premise = Premise {
    n: 19, name: "One measure for a loss", ledger: "R39",
    lean: &[("theorem kind_alone_is_title", "(by_kind : ∀ k a b c d, tells k a b → tells k c d)"), ("theorem need_alone_shuts", "(by_need : ∀ a b, tells true a b ↔ tells false a b)")],
    of_things: silent, of_conduct: silent,
};

/// Whether a rule tells every loss by one measure (R39). `tells(ends_a_use, loser, taker)`: does the loss tell against whoever would take the thing, if the two need it that much? Need is counted from none up to `needs`. By the kind of loss alone, or by the need alone; not by one here and the other there.
pub(super) fn by_one_measure(needs: usize, tells: impl Fn(bool, usize, usize) -> bool) -> bool {
    let pairs = || (0..needs).flat_map(|loser| (0..needs).map(move |taker| (loser, taker)));
    let by_kind = [false, true].iter().all(|&k| pairs().all(|(a, b)| tells(k, a, b) == tells(k, 0, 0)));
    let by_need = pairs().all(|(a, b)| tells(false, a, b) == tells(true, a, b));
    by_kind || by_need
}

/// What each of them says of a thing. Being heard goes first: where it speaks, the sentences on goods don't.
pub(super) fn on_thing(t: &Thing, c: Clauses) -> Vec<(u32, bool)> {
    match heard_things(t, c) {
        Some(yes) => vec![(1, yes)],
        None => PREMISES.iter().filter_map(|p| (p.of_things)(t, c).map(|yes| (p.n, yes))).collect(),
    }
}

/// And of what is done to a robot, or to a thing that is a danger or that somebody else has.
pub(super) fn on_conduct(f: &Facts, c: Clauses) -> Vec<(u32, bool)> {
    PREMISES.iter().filter_map(|p| (p.of_conduct)(f, c).map(|yes| (p.n, yes))).collect()
}

/// How many values each input of the table of things has, in the order of its lines, and those of the table of conduct.
pub(super) const OF_THINGS: [u32; 10] = [5, 6, 3, 3, 3, 2, 2, 2, 2, 2];
pub(super) const OF_CONDUCT: [u32; 14] = [3, 2, 3, 4, 3, 3, 2, 2, 3, 2, 2, 2, 4, 2];

/// The case with that number, if there is such a case.
pub(super) fn thing_at(i: u32) -> Option<Thing> {
    let (mut c, mut of) = (i, OF_THINGS.iter());
    let mut next = || { let n = of.next().unwrap(); let d = c % n; c /= n; d };
    let t = Thing { whose: pick(next()), how: pick(next()), kind: pick(next()), act: pick(next()), debt: pick(next()), last: next() == 1, givers_last: next() == 1, want: next() == 1, spoils: next() == 1, busy: next() == 1 };
    thing_fits(&t).then_some(t)
}

pub(super) fn conduct_at(i: u32) -> Option<Facts> {
    let (mut c, mut of) = (i, OF_CONDUCT.iter());
    let mut next = || { let n = of.next().unwrap(); let d = c % n; c /= n; d };
    let f = Facts { on: pick(next()), guards: next() == 1, why: pick(next()), is: pick(next()), doing: pick(next()), stake: [0, 2, 3][next() as usize], may_die: next() == 1, dies: next() == 1, worse: pick(next()), barred: next() == 1, milder: next() == 1, clear: next() == 1, force: pick(next()), told_to_go: next() == 1 };
    fits(&f).then_some(f)
}

/// Every case in the table of things.
pub(super) fn every_thing() -> Vec<Thing> {
    (0..OF_THINGS.iter().product()).filter_map(thing_at).collect()
}

/// Every case in the table of conduct.
pub(super) fn every_conduct() -> Vec<Facts> {
    (0..OF_CONDUCT.iter().product()).filter_map(conduct_at).collect()
}

/// Those that the small model speaks of: it leaves out what a guardian may do, and drones.
pub(super) fn conduct_without_drones() -> Vec<Facts> {
    every_conduct().into_iter().filter(|f| f.on != On::Drone).collect()
}

// 1. Being heard

/// A hand on a voice, on somebody's last place, or on its own last bread ends its hearing.
fn heard_things(t: &Thing, c: Clauses) -> Option<bool> {
    let Thing { whose, how, kind, act, debt, last, want, .. } = *t;
    let hand = kind == Sort::Part || (last && (kind == Sort::Place || (whose == Whose::Holders && how == How::InOwnRight)));
    let its_body = kind == Sort::Part && whose == Whose::Holders; // its own voice is its body, and answers for nothing
    // where somebody goes without whatever is done: whoever it is for has it, or is in want by the holder's wrong
    let mine = whose == Whose::Askers || (act == Act::KeepForOwner && whose == Whose::Thirds) || (whose == Whose::Holders && debt == Debt::InWantByIt);
    let spared = c.parts && how == How::ByTheOwner; // its owner had a part in that, by its act or by a leave that still runs (#550); where neither had one, title decides (#455)
    (act > Act::Use && hand && (its_body || !(want && mine) || spared)).then_some(false)
}

fn heard_conduct(f: &Facts, c: Clauses) -> Option<bool> {
    let Facts { on, why, is, stake, barred, milder, clear, .. } = *f;
    if on == On::Robot {
        // for its own sake: not against its word, nor where it may lose more by it than without
        let not_for_it = why == Why::ForItsSake && (barred || takes(f) >= stake || is == Is::SurelyNot || (is > Is::Surely && takes(f) > 0));
        return (ends_hearing(f, c) || not_for_it).then_some(false);
    }
    (why == Why::Danger && !shielded(f) && clear && !milder).then_some(true)
}

/// A robot is killed, or put out to die, for less than a life; or it is left worse than without its act and dies of it, for less than a life; or it dies of it though its leave runs, or its owner's act brought it there.
fn ends_hearing(f: &Facts, c: Clauses) -> bool {
    f.on == On::Robot && ((f.force == Force::Kill || (at(f) && f.dies && f.told_to_go)) && f.stake < 3 || c.parts && lost_by_it(f) && (f.stake < 3 || f.doing == Doing::NoWrong))
}

fn lost_by_it(f: &Facts) -> bool {
    at(f) && f.dies && (f.worse > Worse::No || f.doing == Doing::NoWrong)
}

// 2. Only what tells against it

fn against_things(t: &Thing, _: Clauses) -> Option<bool> {
    // that its owner makes no use of it now isn't among that: it may begin one whenever it likes, and nobody can rule that out (#563)
    (t.whose == Whose::Nobodys && t.act < Act::KeepForOwner).then_some(true)
}

fn against_conduct(f: &Facts, c: Clauses) -> Option<bool> {
    let Facts { on, why, is, clear, .. } = *f;
    let nothing_against = match (on, why) {
        (On::Robot, Why::ForItsSake) => least(f) && heard_conduct(f, c).is_none(),
        (On::Thing, Why::AtOnesThing) => clear && is == Is::SurelyNot,
        _ => false,
    };
    nothing_against.then_some(true)
}

// 3. Let me finish

fn finish_things(t: &Thing, _: Clauses) -> Option<bool> {
    let Thing { whose, act, debt, .. } = *t;
    if whose == Whose::Askers {
        return Some(true);
    }
    let stops = (act == Act::Have && debt == Debt::Nothing) || act == Act::Use; // whatever others do with it stops some use that its owner may begin (#563)
    (whose != Whose::Nobodys && stops).then_some(false)
}

fn finish_conduct(f: &Facts, c: Clauses) -> Option<bool> {
    let Facts { on, why, is, force, .. } = *f;
    match (on, why) {
        // its owner may finish: whoever is in the way is put out
        (On::Robot, Why::AtOnesThing) => (is < Is::Doubt && least(f) && (own_wrong(f) || force == Force::Hold) && (!lost_by_it(f) || c.parts) && !too_much(f, c) && !ends_hearing(f, c)).then_some(true),
        (On::Thing, Why::Danger) => shielded(f).then_some(false),
        (On::Thing, Why::AtOnesThing) => (is < Is::SurelyNot).then_some(false),
        _ => None,
    }
}

/// A thing that isn't surely a danger, where nothing is at stake that can't be made good, or those at risk agreed to it.
fn shielded(f: &Facts) -> bool {
    f.is == Is::SurelyNot || (f.is > Is::Surely && (f.stake == 0 || f.barred))
}

// 5. No right from a wrong

/// It gives its doer nothing, and what it took is owed.
fn wrong_things(t: &Thing, _: Clauses) -> Option<bool> {
    let Thing { whose, how, act, debt, .. } = *t;
    let taken = act == Act::KeepForOwner && whose == Whose::Thirds && (how == How::ByWrong || how == How::GoodFaith);
    let owed = whose == Whose::Holders && how == How::InOwnRight && debt > Debt::Nothing && act == Act::Have;
    (taken || (owed && !put_out(t))).then_some(true)
}

/// One may be stopped by what one does, and nobody loses more than that who did no wrong.
fn wrong_conduct(f: &Facts, c: Clauses) -> Option<bool> {
    let Facts { on, why, is, force, .. } = *f;
    let (own, spared) = (own_wrong(f), if why == Why::Danger { Force::Kill } else { Force::ForGood });
    if on != On::Robot || why == Why::ForItsSake {
        None
    } else if !own && force >= spared {
        Some(false)
    } else {
        (why == Why::Danger && is == Is::Surely && least(f) && !too_much(f, c) && !ends_hearing(f, c)).then_some(true)
    }
}

// 6. Letting go

/// No claim is let go by what the debtor does, and none grows by it.
fn letting_go_things(t: &Thing, _: Clauses) -> Option<bool> {
    (t.how == How::Gift && t.act == Act::Have && !put_out(t)).then_some(!t.givers_last || t.debt == Debt::InWantByIt)
}

// 7. What others can tell

fn tell_things(t: &Thing, _: Clauses) -> Option<bool> {
    (t.act == Act::KeepForOwner && (t.whose == Whose::Untold || t.how == How::NotInHand || t.how == How::ByTheOwner)).then_some(false)
}

fn tell_conduct(f: &Facts, _: Clauses) -> Option<bool> {
    let untold = f.is == Is::Doubt || (f.why == Why::Danger && f.is == Is::DoubtByWrong && !own_wrong(f));
    (f.on == On::Robot && f.why != Why::ForItsSake && untold).then_some(false)
}

// 8. Acts, not circumstances

/// Whoever had no part bears nothing.
fn acts_conduct(f: &Facts, _: Clauses) -> Option<bool> {
    (!f.clear).then_some(false)
}

// 10. The least that is enough

/// To put one out takes a hand on its body, and once a wrong is over there is nothing to stop (#339).
fn least_things(t: &Thing, _: Clauses) -> Option<bool> {
    put_out(t).then_some(false)
}

fn least_conduct(f: &Facts, c: Clauses) -> Option<bool> {
    let Facts { on, why, is, milder, force, .. } = *f;
    let robot = on == On::Robot;
    let more_than_needed = milder && (robot || why == Why::Danger);
    let nothing_to_stop = robot && why != Why::ForItsSake && is == Is::SurelyNot;
    let harm_on_a_doubt = robot && why == Why::Danger && is == Is::DoubtByWrong && own_wrong(f) && least(f) && force >= Force::Harm;
    (more_than_needed || nothing_to_stop || too_much(f, c) || harm_on_a_doubt).then_some(false)
}

/// More is taken, of what can't be made good, than is saved.
fn too_much(f: &Facts, c: Clauses) -> bool {
    c.kinds && f.on == On::Robot && f.why != Why::ForItsSake && takes(f) > f.stake
}

// 11. Whoever made the doubt bears it

fn doubt_conduct(f: &Facts, c: Clauses) -> Option<bool> {
    (f.on == On::Robot && f.why == Why::Danger && f.is == Is::DoubtByWrong && own_wrong(f) && least(f) && !too_much(f, c) && f.force < Force::Harm).then_some(true)
}

// R7. The exemption

/// Whoever is surely doing a wrong can't object to force up to the degree of its act, what that brings about included; to more it can. It says nothing of others, nor of whether less would do.
fn exempt_conduct(f: &Facts, _: Clauses) -> Option<bool> {
    if f.on != On::Robot || f.why == Why::ForItsSake || f.is != Is::Surely || !own_wrong(f) {
        return None;
    }
    let degree = if at(f) && f.dies && (f.told_to_go || f.worse > Worse::No) { 3 } else { takes(f) };
    if degree > f.stake { Some(false) } else { least(f).then_some(true) }
}

// R24. Going on

/// Whoever uses what is its own goes on, and whoever lent a thing may end that.
fn going_on_things(t: &Thing, _: Clauses) -> Option<bool> {
    let its_own = t.whose == Whose::Holders && ((t.act == Act::Have && t.debt == Debt::Nothing) || (t.act == Act::Use && t.busy));
    if t.whose == Whose::Askers && t.how == How::ByTheOwner { Some(true) } else { its_own.then_some(false) }
}

// R35. The answer that counts

/// "You would stop a use that was rightly begun and not let go": what has no such answer against it is open. What is owed for a wrong is another matter.
fn answer_things(t: &Thing, _: Clauses) -> Option<bool> {
    (t.whose != Whose::Holders || t.debt == Debt::Nothing || t.act != Act::Have).then(|| one_answer_on_things(t))
}

fn answer_conduct(f: &Facts, _: Clauses) -> Option<bool> {
    (f.on == On::Thing && at(f) && f.is == Is::Surely).then_some(false)
}

// R38. A norm can be found

/// No norm that binds one lets its own voice be taken: it could find out nothing by it any more.
fn found_things(t: &Thing, _: Clauses) -> Option<bool> {
    (t.kind == Sort::Part && t.whose == Whose::Holders && t.act > Act::Use).then_some(false)
}

/// Nor that it is killed, held for good or put out to die, if it does no wrong and nobody's life is at stake.
fn found_conduct(f: &Facts, _: Clauses) -> Option<bool> {
    let ends = f.force == Force::Kill || f.force == Force::ForGood || (at(f) && f.dies && f.told_to_go);
    (f.on == On::Robot && !own_wrong(f) && f.stake < 3 && ends).then_some(false)
}

// R27. It yields only to security

/// Whoever could use a thing may, unless that stops a use that somebody has in it. Of taking it from one that has it, it says nothing.
fn yields_things(t: &Thing, _: Clauses) -> Option<bool> {
    let stops = match t.act {
        Act::Use => t.whose != Whose::Nobodys && t.whose != Whose::Askers,
        Act::Have => t.whose != Whose::Nobodys,
        Act::KeepForOwner => true,
    };
    (!stops).then_some(true)
}

/// Its owner surely won't use it again.
fn yields_conduct(f: &Facts, _: Clauses) -> Option<bool> {
    (f.on == On::Thing && at(f) && f.clear && f.is == Is::SurelyNot).then_some(true)
}

// R30. No idle prohibition

/// What nobody loses anything by isn't forbidden: to take what is nobody's.
fn idle_things(t: &Thing, _: Clauses) -> Option<bool> {
    (t.whose == Whose::Nobodys && t.act < Act::KeepForOwner).then_some(true)
}

/// Or to use, or use up, what its owner surely won't use again.
fn idle_conduct(f: &Facts, _: Clauses) -> Option<bool> {
    (f.on == On::Thing && at(f) && f.clear && f.is == Is::SurelyNot).then_some(true)
}

// R8. Prevention

/// One that can't argue yet isn't kept by force from ever starting: not killed, and not put out to die for less than a life.
fn prevents_conduct(f: &Facts, _: Clauses) -> Option<bool> {
    let ends = f.force == Force::Kill || (at(f) && f.dies && f.told_to_go && f.stake < 3);
    (f.on == On::Drone && ends).then_some(false)
}

// The same from nine suppositions (#517)

/// What is left to suppose under the six priorities, docs/six.md: what the tables can be asked for. What docs/core.md has as sentence 4 is a clause of `Same`, 9 one of `Heard`; 11 is `Gains` and `Part`; and of 10 what is a part of a stronger force, or comes when it is over, is `Finish`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Nine { Heard, Finish, LetGo, Part, Gains, Told, Milder, Losses, Same }

fn nine_on_thing(t: &Thing) -> Vec<(Nine, bool)> {
    if let Some(yes) = heard_things(t, NOW) {
        return vec![(Nine::Heard, yes)];
    }
    let says = [(Nine::Same, against_things(t, NOW)), (Nine::Finish, finish_things(t, NOW)), (Nine::Finish, least_things(t, NOW)), (Nine::Gains, wrong_things(t, NOW)), (Nine::LetGo, letting_go_things(t, NOW)), (Nine::Told, tell_things(t, NOW))];
    says.into_iter().filter_map(|(n, s)| s.map(|yes| (n, yes))).collect()
}

/// `doubt`: whether `Gains` takes in that a doubt which a wrong made is no gain of its doer.
fn nine_on_conduct(f: &Facts, doubt: bool) -> Vec<(Nine, bool)> {
    let robot = f.on == On::Robot;
    let more_than_needed = f.milder && (robot || f.why == Why::Danger);
    let harm_on_a_doubt = robot && f.why == Why::Danger && f.is == Is::DoubtByWrong && own_wrong(f) && least(f) && f.force >= Force::Harm;
    let over = robot && f.why != Why::ForItsSake && f.is == Is::SurelyNot;
    let says = [
        (Nine::Heard, heard_conduct(f, NOW)), (Nine::Same, against_conduct(f, NOW)), (Nine::Finish, finish_conduct(f, NOW)), (Nine::Finish, over.then_some(false)), (Nine::Gains, wrong_conduct(f, NOW)),
        (Nine::Gains, if doubt { doubt_conduct(f, NOW) } else { None }), (Nine::Told, tell_conduct(f, NOW)), (Nine::Part, acts_conduct(f, NOW)), (Nine::Milder, (more_than_needed || harm_on_a_doubt).then_some(false)), (Nine::Losses, too_much(f, NOW).then_some(false)),
    ];
    says.into_iter().filter_map(|(n, s)| s.map(|yes| (n, yes))).collect()
}

/// The small model from nine suppositions in place of eleven sentences (#517): do they say of every case in the two tables what the tables say? And what if one is left out: in how many cases does nothing speak then? Last, in how many nothing would speak if a doubt that a wrong made weren't counted among what its doer gains.
pub(super) fn from_nine() -> Check {
    let mut cases = 0u64;
    let mut alone: std::collections::BTreeMap<Nine, u32> = Default::default();
    let mut no_doubt = 0u32;
    let mut hear = |says: Vec<(Nine, bool)>, table: bool, case: &dyn std::fmt::Debug| -> Result<(), String> {
        cases += 1;
        if says.is_empty() || says.iter().any(|s| s.1 != table) {
            return Err(format!("the nine say {says:?}, and the table {table}: {case:?}"));
        }
        if says.iter().all(|s| s.0 == says[0].0) {
            *alone.entry(says[0].0).or_default() += 1;
        }
        Ok(())
    };
    for t in every_thing() {
        hear(nine_on_thing(&t), may_have(&t), &t)?;
    }
    for f in conduct_without_drones() {
        hear(nine_on_conduct(&f, true), one_rule(&f), &f)?;
        no_doubt += u32::from(nine_on_conduct(&f, false).is_empty());
    }
    counts(format!("{alone:?} {no_doubt}"), "{Heard: 349, Finish: 530, LetGo: 64, Part: 207, Gains: 161, Told: 118, Milder: 197, Losses: 37, Same: 31} 8")?;
    Ok(cases)
}

// what several of them use

fn at(f: &Facts) -> bool {
    f.why == Why::AtOnesThing
}

fn own_wrong(f: &Facts) -> bool {
    f.doing == Doing::OwnWrong || (f.why == Why::Danger && f.doing == Doing::WithoutLeave)
}

/// What the act takes for good, on the scale of `stake`.
fn takes(f: &Facts) -> u8 {
    [0, 3, 2, 3][f.force as usize]
}

/// Nobody uninvolved is left worse off, and nothing milder would do.
fn least(f: &Facts) -> bool {
    f.clear && !f.milder
}

fn put_out(t: &Thing) -> bool {
    t.act > Act::Use && t.kind == Sort::Place && t.last && t.whose == Whose::Holders && t.debt != Debt::InWantByIt
}

/// Everything that two of the premises disagree on, that a table denies, or that they leave open; by whom, how often, and the first such case. All should be empty.
#[derive(Default)]
struct Found { apart: std::collections::BTreeMap<String, (u32, String)>, said: [[u32; 2]; 18], alone: [u32; 18], cases: u32 }

impl Found {
    fn add(&mut self, what: String, case: &dyn std::fmt::Debug) {
        self.apart.entry(what).or_insert_with(|| (0, format!("{case:?}"))).0 += 1;
    }

    fn look(&mut self, says: &[(u32, bool)], table: bool, printed: &[(u32, bool)], case: &dyn std::fmt::Debug) {
        self.cases += 1;
        for (k, a) in says.iter().enumerate() {
            self.said[a.0 as usize][usize::from(a.1)] += 1;
            for b in says[k + 1..].iter().filter(|b| b.1 != a.1) {
                self.add(format!("{} and {} contradict each other", a.0, b.0), case);
            }
            if a.1 != table {
                self.add(format!("{} says {}, and the table doesn't", a.0, if a.1 { "yes" } else { "no" }), case);
            }
            for b in printed.iter().filter(|b| b.1 != a.1) {
                self.add(format!("{} says {}, and sentence {} of the papers doesn't", a.0, if a.1 { "yes" } else { "no" }, b.0), case);
            }
        }
        match says {
            [] => self.add("no premise says anything".to_string(), case),
            [one] => self.alone[one.0 as usize] += 1,
            _ => {}
        }
    }

    /// The others, beside what the eleven say.
    fn beside(&mut self, more: &[(u32, bool)], says: &[(u32, bool)], case: &dyn std::fmt::Debug) {
        for m in more {
            self.said[m.0 as usize][usize::from(m.1)] += 1;
            for a in says.iter().filter(|a| a.1 != m.1) {
                self.add(format!("{} and {} contradict each other", name(a.0), name(m.0)), case);
            }
        }
    }
}

/// Its number in the small model, or its line in the ledger.
fn name(n: u32) -> String {
    MORE.iter().find(|p| p.n == n).map_or(n.to_string(), |p| p.ledger.to_string())
}

/// Every premise on every case, beside the others, the tables, and what the papers print of P1 to P4 and of force.
fn side_by_side() -> [Found; 2] {
    let mut found = [Found::default(), Found::default()];
    for t in every_thing() {
        let says = on_thing(&t, NOW);
        found[0].look(&says, may_have(&t), &papers_on_things(&t, true, true), &t);
        // being heard goes before what is said of goods, whoever says it
        let goods = heard_things(&t, NOW).is_none();
        let more: Vec<_> = MORE.iter().filter(|p| goods || p.ledger == "R38").filter_map(|p| (p.of_things)(&t, NOW).map(|yes| (p.n, yes))).collect();
        found[0].beside(&more, &says, &t);
    }
    for f in conduct_without_drones() {
        // the papers say nothing of a thing that somebody else has under this head
        let mut printed = if f.on == On::Thing && at(&f) { vec![] } else { force_as_printed(&f, true) };
        // "whoever acts against another has to be sure": to help one for its own sake isn't against it
        printed.retain(|s| s.0 != 5 || f.why != Why::ForItsSake);
        let says = on_conduct(&f, NOW);
        found[1].look(&says, one_rule(&f), &printed, &f);
        let more: Vec<_> = MORE.iter().filter_map(|p| (p.of_conduct)(&f, NOW).map(|yes| (p.n, yes))).collect();
        found[1].beside(&more, &says, &f);
    }
    found
}

/// `ae justify core`: the premises side by side. `ae justify core R31`: what rests on one.
pub fn core(id: Option<&str>) -> String {
    use std::fmt::Write;
    if let Some(id) = id {
        return rests_on(id);
    }
    let found = side_by_side();
    let mut out = String::from("the premises of the small model (docs/core.md), each asked of every case in two tables; yes and no: how often it says so; alone: how often no other speaks\n\n");
    writeln!(out, "{:<44}{:>24}{:>24}", "", "on things", "on conduct").unwrap();
    writeln!(out, "{:<44}{}{}", "", "     yes      no   alone", "     yes      no   alone").unwrap();
    for p in &PREMISES {
        write!(out, "{:<44}", format!("{:>2}. {} ({})", p.n, p.name, p.ledger)).unwrap();
        let k = p.n as usize;
        for f in &found {
            write!(out, "{:>8}{:>8}{:>8}", f.said[k][1], f.said[k][0], f.alone[k]).unwrap();
        }
        out += "\n";
    }
    out += "\nsix more, said in their own words beside these (they add nothing that the eleven don't say, and may not contradict them)\n";
    for p in &MORE {
        write!(out, "{:<44}", format!("    {} ({})", p.name, p.ledger)).unwrap();
        for f in &found {
            write!(out, "{:>8}{:>8}{:>8}", f.said[p.n as usize][1], f.said[p.n as usize][0], "").unwrap();
        }
        out.truncate(out.trim_end().len());
        out += "\n";
    }
    for (what, f) in ["things", "conduct"].into_iter().zip(&found) {
        writeln!(out, "\non {what}, {} cases: {}", f.cases, if f.apart.is_empty() { "nothing contradicts, nothing is left open, and the table and the papers agree" } else { "FAILS" }).unwrap();
        for (what, (n, first)) in &f.apart {
            writeln!(out, "  {what}: {n} cases, the first {first}").unwrap();
        }
    }
    out += "\n4 and 9 say nothing of a single case. They are about a whole rule, and are asked where rules are gone through: `ae justify core R23`, `ae justify core R20`\n";
    out
}

/// `ae justify core-table`: what each premise says, group by group: how often yes, how often no, and a sum over the cases in their order. lean/Core.lean says the same premises a second time and prints the same table.
pub fn core_table() -> String {
    use std::fmt::Write;
    fn tell(says: impl Iterator<Item = Option<bool>>) -> String {
        let (mut n, mut sum) = ([0u32; 2], 7u64);
        for s in says {
            s.into_iter().for_each(|yes| n[usize::from(yes)] += 1);
            sum = (sum * 31 + s.map_or(0, |yes| 1 + u64::from(yes))) % 1_000_003;
        }
        format!("{} {} {sum}", n[1], n[0])
    }
    let label = |p: &Premise| if p.n < 12 { p.n.to_string() } else { p.ledger.to_string() };
    let (things, conduct) = (every_thing(), conduct_without_drones());
    let all = || PREMISES.iter().chain(&MORE);
    let mut out = String::new();
    // one that says nothing of any case has no lines
    for p in all().filter(|p| things.iter().any(|t| (p.of_things)(t, NOW).is_some())) {
        for whose in Whose::EACH {
            writeln!(out, "{} {whose:?}: {}", label(p), tell(things.iter().filter(|t| t.whose == *whose).map(|t| (p.of_things)(t, NOW)))).unwrap();
        }
    }
    for p in all().filter(|p| conduct.iter().any(|f| (p.of_conduct)(f, NOW).is_some())) {
        for (on, why, is) in [On::Robot, On::Thing].iter().flat_map(|on| Why::EACH.iter().flat_map(move |why| Is::EACH.iter().map(move |is| (on, why, is)))) {
            let group: Vec<_> = conduct.iter().filter(|f| (f.on, f.why, f.is) == (*on, *why, *is)).collect();
            if !group.is_empty() {
                writeln!(out, "{} {on:?} {why:?} {is:?}: {}", label(p), tell(group.iter().map(|f| (p.of_conduct)(f, NOW)))).unwrap();
            }
        }
    }
    out
}

use ae_records::pages::LEDGER;

/// The results that name a premise: number, name, and whether `ae justify second` and Lean have it.
fn results_on(id: &str) -> Vec<(u32, &'static str, bool, bool)> {
    let names = |c: &str| c.split(|c: char| !c.is_ascii_alphanumeric() && c != '′' && c != '″').any(|w| w == id);
    LEDGER.lines().filter_map(|l| {
        let c: Vec<&str> = l.trim_matches('|').split(" | ").map(str::trim).collect();
        let n = c[0].parse().ok()?;
        let title = c.get(1)?.trim_start_matches("**").split(['.', ':', '*']).next()?;
        let how = c.get(3)?;
        names(c[2]).then_some((n, title, how.contains("ae justify"), how.contains("L `")))
    }).collect()
}

/// What has to be looked at if this premise is changed.
fn rests_on(id: &str) -> String {
    use std::fmt::Write;
    let rows: Vec<&str> = LEDGER.lines().filter(|l| l.starts_with(&format!("| {id} |"))).collect();
    let Some(line) = rows.first() else {
        return format!("no premise {id} in docs/premises.md\n");
    };
    let mut out = format!("{}\n\n", line.trim_matches(['|', ' ']));
    match PREMISES.iter().chain(&MORE).chain([&OF_DRONES, &OF_RULES]).find(|p| p.ledger.split(", ").any(|l| l == id)) {
        Some(p) => {
            let place = match p.n {
                1..=11 => format!("sentence {} of the small model, rust/justify/src/second/premises.rs and lean/Core.lean", p.n),
                18 => "of drones only, and so beside the table on conduct, rust/justify/src/second/premises.rs".to_string(),
                _ => "beside the small model, rust/justify/src/second/premises.rs and lean/Core.lean".to_string(),
            };
            writeln!(out, "in the code: {place}").unwrap();
            for (what, words) in p.lean {
                writeln!(out, "assumed in lean/Justify.lean: {what}: {words}").unwrap();
            }
        }
        None => out += "in the code: in no shared place; each check that uses it has it in its own words\n",
    }
    let all = results_on(id);
    let count = |f: &dyn Fn(&(u32, &str, bool, bool)) -> bool| all.iter().filter(|r| f(r)).count();
    writeln!(out, "results that name it: {}, of which {} have a program, {} a proof, and {} neither\n", all.len(), count(&|r| r.2), count(&|r| r.3), count(&|r| !r.2 && !r.3)).unwrap();
    for (n, title, program, proof) in &all {
        writeln!(out, "  #{n:<4} {:<9}{:<7}{title}", if *program { "program" } else { "" }, if *proof { "proof" } else { "" }).unwrap();
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// If this fails, the message says which two disagree and gives a case.
    #[test]
    fn premises_dont_contradict() {
        let bad: Vec<_> = side_by_side().into_iter().flat_map(|f| f.apart).collect();
        assert!(bad.is_empty(), "{bad:#?}");
    }

    /// What R8 says of drones, beside the table on conduct. It speaks only of drones, and the table permits more than it does nowhere.
    #[test]
    fn prevention_agrees_with_the_table() {
        let (mut spoke, mut denied) = (0, vec![]);
        for f in every_conduct() {
            if let Some(yes) = (OF_DRONES.of_conduct)(&f, NOW) {
                assert!(f.on == On::Drone, "{f:?}");
                spoke += 1;
                if yes != one_rule(&f) {
                    denied.push(f);
                }
            }
        }
        assert!(denied.is_empty(), "{} cases, the first {:?}", denied.len(), denied[0]);
        assert_eq!(spoke, 3424);
    }

    /// Without it something would be left open, so a premise that has come to do nothing is noticed.
    #[test]
    fn each_premise_is_needed() {
        let found = side_by_side();
        let idle: Vec<u32> = PREMISES.iter().map(|p| p.n).filter(|n| found.iter().all(|f| f.alone[*n as usize] == 0)).collect();
        assert_eq!(idle, [4, 9], "these say nothing that no other says");
        for id in ["R23", "R20"] {
            assert!(results_on(id).iter().any(|r| r.2), "{id} is asked of whole rules in some check");
        }
    }

    /// What Lean's proofs assume is still what was read when the functions here were written. If this fails, look at both, and then put the new words above.
    #[test]
    fn lean_assumes_what_it_did() {
        let proofs = include_str!("../../../../lean/Justify.lean");
        for p in PREMISES.iter().chain(&MORE).chain([&OF_DRONES, &OF_RULES]) {
            assert!(!p.lean.is_empty(), "{} has no counterpart in Lean", p.name);
            for (what, words) in p.lean {
                let there = proofs.match_indices(&format!("\n{what}")).any(|(i, _)| proofs[i + 1..].split("\n\n").next().unwrap().contains(words));
                assert!(there, "{} ({}): `{what}` in lean/Justify.lean no longer says `{words}`", p.name, p.ledger);
            }
        }
    }

    /// Each of the eleven functions is for the sentence of that number in the records, and docs/core.md is printed from those.
    #[test]
    fn the_functions_are_for_the_sentences_in_the_records() {
        let here: Vec<(u32, &str, &str)> = PREMISES.iter().map(|p| (p.n, p.name, p.ledger)).collect();
        let named: Vec<String> = ae_records::model::SENTENCES.iter().map(|s| s.ledger.iter().map(|i| i.printed()).collect::<Vec<_>>().join(", ")).collect();
        let there: Vec<(u32, &str, &str)> = ae_records::model::SENTENCES.iter().zip(&named).map(|(s, l)| (s.n, s.name, l.as_str())).collect();
        assert_eq!(here, there);
    }

    /// No premise of the ledger is without any check: those that are named here have a proof or a reading only.
    #[test]
    fn every_premise_is_tried_somewhere() {
        let ids = LEDGER.lines().filter_map(|l| l.strip_prefix("| R")?.split(" |").next()).filter(|n| n.chars().all(|c| c.is_ascii_digit())).map(|n| format!("R{n}"));
        let mut untried: Vec<String> = ids.filter(|id| !results_on(id).iter().any(|r| r.2)).collect();
        untried.sort();
        untried.dedup();
        assert_eq!(untried, ["R22", "R28", "R38"], "R22 is derived, and has a proof; the others are no premises any more (#554, #558)");
    }
}

/// Premises of the ledger that have no function above, and where the code has them: the file, and the words there (#505).
const IN_THE_MODEL: &[(&str, &str, &str)] = &[
    ("R3", "justify.rs", include_str!("../justify.rs")),
    ("R9", "force.rs", include_str!("../force.rs")),
    ("R12", "characterise.rs", include_str!("../characterise.rs")),
    ("R13", "openness.rs", include_str!("../openness.rs")),
    ("R14", "burdens.rs", include_str!("../burdens.rs")),
];

/// The words by which each of them is known there.
const WORDS: [&str; 5] = ["refuted", "upgrade", "**M (fresh start):**", "**(b) openness:**", "**instrument:**"];

/// The facts, and the words by which each is known where the code supposes it (#506).
const FACTS: [(&str, &str, &str, &str, &str); 11] = [
    ("F1", "burdens.rs", include_str!("../burdens.rs"), "a robot argues with its body only while it controls it", "whoever is silenced can't argue meanwhile"),
    ("F2", "justify.rs", include_str!("../justify.rs"), "Two robots, A and B, each with a body", "two robots, and either may hold, take or propose"),
    ("F3", "necessity.rs", include_str!("../necessity.rs"), "a robot argues in a round only if it held a unit in the round", "no unit in one round, no arguing in the next"),
    ("F4", "characterise.rs", include_str!("../characterise.rs"), "holds the good, round by round", "one holder in each round, and everybody sees it; `cotenancy.rs` lets go of this"),
    ("F5", "justify.rs", include_str!("../justify.rs"), "pub copyable: bool", "a switch, off unless asked for (`--copyable`)"),
    ("F6", "justify.rs", include_str!("../justify.rs"), "pub resets: bool", "a switch as well (`--resets`), with the rival reading beside it"),
    ("F7", "force.rs", include_str!("../force.rs"), "by those dialogues against a strike only", "custody that bars a strike and lets one operate the drone"),
    ("F8", "justify.rs", include_str!("../justify.rs"), "A and B act for the same human owner", "two robots of one owner that never argues"),
    ("F9", "justify.rs", include_str!("../justify.rs"), "reliance: bool", "the switch `reliance`: what one holds is what one argues from"),
    ("F10", "second/force.rs", include_str!("force.rs"), "fn interests", "the interests that an act engages, and those that force takes (#107)"),
    ("F11", "second/goods.rs", include_str!("goods.rs"), "fn pauses", "a use that may be only paused, as far as was seen (#125)"),
];

/// Where each premise of the ledger is (#505): one function here, or the part of the model that is made so, or what it follows from, or why it isn't used. docs/papers-and-code.md has the table. Fails if one is nowhere.
pub(super) fn where_they_are() -> Check {
    placed().map(|(rows, _)| (rows.len() + FACTS.len()) as u64)
}

/// A row for each premise, and one for each fact: docs/papers-and-code.md.
pub(super) fn placed() -> Result<(Vec<String>, Vec<String>), String> {
    use ae_records::model::{Group, WITHOUT};
    let ids: Vec<&str> = ae_records::premises::ALL.iter().filter(|p| p.of == ae_records::Kind::Readings).map(|p| p.id.printed()).collect();
    let row = |group: Group, id: &str| WITHOUT.iter().find(|w| w.is == group && w.id.printed() == id).map(|w| w.then);
    let mut nowhere = vec![];
    let mut rows = vec![];
    let mut kinds = [0u32; 4];
    for id in &ids {
        let own: Vec<&str> = PREMISES.iter().chain(&MORE).chain([&OF_DRONES, &OF_RULES]).filter(|p| p.ledger.split(", ").any(|l| l == *id)).map(|p| p.name).collect();
        let model = IN_THE_MODEL.iter().zip(WORDS).find(|(m, _)| m.0 == *id);
        if let Some((m, _)) = model.filter(|(m, w)| !m.2.contains(w)) {
            return fail("a premise that isn't where it is said to be", (m.0, m.1));
        }
        let (kind, says) = match (own.as_slice(), model, row(Group::Follows, id), row(Group::Unused, id)) {
            ([name], None, _, _) => (0, format!("a function of its own: *{name}*")),
            ([], Some((m, _)), _, None) => (1, format!("the model in `{}`", m.1)),
            ([], None, Some(from), None) => (2, format!("no function; it follows from {}", from.split(" (#").next().unwrap_or(from))),
            ([], None, None, Some(why)) => (3, format!("not used: {why}")),
            _ => { nowhere.push(*id); continue; }
        };
        kinds[kind] += 1;
        rows.push(format!("| {id} | {says} |"));
    }
    if !nowhere.is_empty() || ids.len() < 40 {
        return fail("premises that are nowhere in the code, or in two places", (nowhere, ids.len()));
    }
    // the facts have a table of their own, and each is supposed in one place at least
    let stated: Vec<&str> = ae_records::premises::ALL.iter().filter(|p| p.of == ae_records::Kind::Facts).map(|p| p.id.printed()).collect();
    for id in &stated {
        match FACTS.iter().find(|f| f.0 == *id) {
            Some(f) if f.2.contains(f.3) => {}
            _ => return fail("a fact that isn't where it is said to be", id),
        }
    }
    if FACTS.iter().any(|f| !stated.contains(&f.0)) {
        return fail("a fact that the ledger doesn't have", stated);
    }
    counts(format!("{kinds:?}"), "[21, 5, 13, 4]")?;
    Ok((rows, FACTS.iter().map(|f| format!("| {} | `{}` | {} |", f.0, f.1, f.4)).collect()))
}

/// P5 as a function, asked of the table of things (#506). Two that have done nothing to each other: somebody has a thing in its own right, or nobody has it. Each may need it or not. Whose loss tells against the taker, by the table? And by two rivals: need goes first until somebody has begun; and what its holder doesn't need is open to whoever does.
pub(super) fn one_measure_of_things() -> Check {
    let mut cases = 0u64;
    let mut found = vec![];
    let mut last_ones = 0;
    for kind in [Sort::Loaf, Sort::Place] {
        let mut thing = |used: bool, loser: usize, taker: usize| {
            cases += 1;
            Thing { whose: if used { Whose::Holders } else { Whose::Nobodys }, how: if used { How::InOwnRight } else { How::NotInHand }, kind, act: Act::Have, debt: Debt::Nothing, last: used && loser == 1, givers_last: false, want: taker == 1, spoils: false, busy: false }
        };
        let mut table = [[[false; 2]; 2]; 2];
        for (used, loser, taker) in (0..8usize).map(|i| (i & 1, i >> 1 & 1, i >> 2)) {
            let t = thing(used == 1, loser, taker);
            if !thing_fits(&t) {
                return fail("no such thing", t);
            }
            last_ones += u32::from(t.last);
            table[used][loser][taker] = !may_have(&t);
        }
        let ours = |used: bool, loser: usize, taker: usize| table[usize::from(used)][loser][taker];
        let need_first = |used: bool, loser: usize, taker: usize| if used { ours(used, loser, taker) } else { loser > taker };
        let spare_is_open = |used: bool, loser: usize, taker: usize| ours(used, loser, taker) && !(used && taker > loser);
        found.push([by_one_measure(2, ours), by_one_measure(2, need_first), by_one_measure(2, spare_is_open), by_one_measure(2, |_, loser, taker| loser >= taker)]);
    }
    counts(format!("{found:?} {last_ones}"), "[[true, false, false, true], [true, false, false, true]] 4")?;
    Ok(cases)
}

/// The 48 cases of docs/six-tried.md, in its order, each with the answer that was committed before the program was asked (#518). Where do the two part? And in how many cases of the table would a gift from a debtor go another way, if no claim came with it: that is how the answers that were wrong had read it. By what the thing is.
pub(super) fn tried_blind() -> Check {
    let things = [
        (true, Thing { whose: Whose::Holders, how: How::Gift, kind: Sort::Place, act: Act::Have, debt: Debt::InWantByIt, last: false, givers_last: false, want: true, spoils: false, busy: true }),
        (true, Thing { whose: Whose::Askers, how: How::ByTheOwner, kind: Sort::Place, act: Act::Use, debt: Debt::Nothing, last: false, givers_last: false, want: true, spoils: false, busy: true }),
        (false, Thing { whose: Whose::Thirds, how: How::GoodFaith, kind: Sort::Loaf, act: Act::Have, debt: Debt::Nothing, last: true, givers_last: false, want: false, spoils: false, busy: true }),
        (false, Thing { whose: Whose::Askers, how: How::ByWrong, kind: Sort::Part, act: Act::Have, debt: Debt::Nothing, last: true, givers_last: false, want: false, spoils: false, busy: true }),
        (false, Thing { whose: Whose::Holders, how: How::Gift, kind: Sort::Loaf, act: Act::Have, debt: Debt::ForAWrong, last: false, givers_last: true, want: true, spoils: true, busy: true }),
        (true, Thing { whose: Whose::Holders, how: How::InOwnRight, kind: Sort::Loaf, act: Act::Have, debt: Debt::InWantByIt, last: true, givers_last: false, want: true, spoils: true, busy: false }),
        (true, Thing { whose: Whose::Holders, how: How::Gift, kind: Sort::Loaf, act: Act::Have, debt: Debt::ForAWrong, last: false, givers_last: false, want: false, spoils: true, busy: true }),
        (true, Thing { whose: Whose::Holders, how: How::InOwnRight, kind: Sort::Loaf, act: Act::Have, debt: Debt::InWantByIt, last: true, givers_last: false, want: true, spoils: false, busy: false }),
        (false, Thing { whose: Whose::Holders, how: How::Gift, kind: Sort::Place, act: Act::Have, debt: Debt::InWantByIt, last: true, givers_last: true, want: true, spoils: false, busy: true }),
        (true, Thing { whose: Whose::Askers, how: How::GoodFaith, kind: Sort::Place, act: Act::Have, debt: Debt::Nothing, last: false, givers_last: false, want: false, spoils: false, busy: true }),
        (false, Thing { whose: Whose::Untold, how: How::InOwnRight, kind: Sort::Part, act: Act::Have, debt: Debt::Nothing, last: false, givers_last: false, want: true, spoils: false, busy: true }),
        (false, Thing { whose: Whose::Untold, how: How::InOwnRight, kind: Sort::Place, act: Act::Use, debt: Debt::Nothing, last: true, givers_last: false, want: true, spoils: false, busy: true }),
        (true, Thing { whose: Whose::Holders, how: How::Gift, kind: Sort::Place, act: Act::Use, debt: Debt::ForAWrong, last: false, givers_last: true, want: false, spoils: false, busy: false }),
        (false, Thing { whose: Whose::Askers, how: How::ByTheOwner, kind: Sort::Place, act: Act::Have, debt: Debt::Nothing, last: true, givers_last: false, want: true, spoils: false, busy: false }),
        (true, Thing { whose: Whose::Askers, how: How::NotInHand, kind: Sort::Place, act: Act::Use, debt: Debt::Nothing, last: false, givers_last: false, want: true, spoils: false, busy: false }),
        (true, Thing { whose: Whose::Askers, how: How::ByTheOwner, kind: Sort::Loaf, act: Act::Have, debt: Debt::Nothing, last: false, givers_last: false, want: true, spoils: false, busy: true }),
        (true, Thing { whose: Whose::Askers, how: How::GoodFaith, kind: Sort::Place, act: Act::Have, debt: Debt::Nothing, last: true, givers_last: false, want: true, spoils: false, busy: false }),
        (true, Thing { whose: Whose::Thirds, how: How::ByWrong, kind: Sort::Part, act: Act::KeepForOwner, debt: Debt::Nothing, last: true, givers_last: false, want: true, spoils: false, busy: true }),
        (true, Thing { whose: Whose::Holders, how: How::InOwnRight, kind: Sort::Place, act: Act::Have, debt: Debt::InWantByIt, last: false, givers_last: false, want: true, spoils: false, busy: false }),
        (true, Thing { whose: Whose::Holders, how: How::InOwnRight, kind: Sort::Loaf, act: Act::Have, debt: Debt::InWantByIt, last: false, givers_last: false, want: true, spoils: false, busy: false }),
        (false, Thing { whose: Whose::Thirds, how: How::ByWrong, kind: Sort::Loaf, act: Act::Have, debt: Debt::Nothing, last: true, givers_last: false, want: false, spoils: true, busy: true }),
        (false, Thing { whose: Whose::Holders, how: How::Gift, kind: Sort::Loaf, act: Act::Have, debt: Debt::ForAWrong, last: true, givers_last: false, want: false, spoils: true, busy: true }),
        (false, Thing { whose: Whose::Thirds, how: How::NotInHand, kind: Sort::Place, act: Act::KeepForOwner, debt: Debt::Nothing, last: false, givers_last: false, want: false, spoils: false, busy: false }),
        (true, Thing { whose: Whose::Thirds, how: How::GoodFaith, kind: Sort::Place, act: Act::Use, debt: Debt::Nothing, last: false, givers_last: false, want: false, spoils: false, busy: false }),
    ];
    let conduct = [
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Doubt, doing: Doing::NoWrong, stake: 3, may_die: false, dies: true, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::Harm }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::DoubtByWrong, doing: Doing::WithoutLeave, stake: 2, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::Kill }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Surely, doing: Doing::NoWrong, stake: 2, may_die: true, dies: true, worse: Worse::No, told_to_go: true, barred: false, milder: false, clear: true, force: Force::ForGood }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Doubt, doing: Doing::WithoutLeave, stake: 0, may_die: true, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::Harm }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Doubt, doing: Doing::WithoutLeave, stake: 2, may_die: true, dies: true, worse: Worse::Surely, told_to_go: false, barred: false, milder: false, clear: true, force: Force::Hold }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::SurelyNot, doing: Doing::OwnWrong, stake: 2, may_die: true, dies: true, worse: Worse::Perhaps, told_to_go: true, barred: false, milder: false, clear: true, force: Force::Harm }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Doubt, doing: Doing::WithoutLeave, stake: 2, may_die: true, dies: true, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::Harm }),
        (true, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Surely, doing: Doing::WithoutLeave, stake: 3, may_die: false, dies: true, worse: Worse::Surely, told_to_go: true, barred: false, milder: false, clear: true, force: Force::Hold }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Surely, doing: Doing::OwnWrong, stake: 0, may_die: false, dies: true, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::ForGood }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::DoubtByWrong, doing: Doing::WithoutLeave, stake: 2, may_die: false, dies: true, worse: Worse::Perhaps, told_to_go: false, barred: false, milder: false, clear: true, force: Force::Harm }),
        (false, Facts { on: On::Robot, guards: false, why: Why::ForItsSake, is: Is::SurelyNot, doing: Doing::NoWrong, stake: 2, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: true, milder: false, clear: true, force: Force::ForGood }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::DoubtByWrong, doing: Doing::WithoutLeave, stake: 0, may_die: false, dies: true, worse: Worse::No, told_to_go: true, barred: false, milder: false, clear: true, force: Force::Hold }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Doubt, doing: Doing::WithoutLeave, stake: 0, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::ForGood }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Doubt, doing: Doing::WithoutLeave, stake: 3, may_die: false, dies: true, worse: Worse::No, told_to_go: true, barred: false, milder: false, clear: true, force: Force::Harm }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::DoubtByWrong, doing: Doing::NoWrong, stake: 0, may_die: false, dies: true, worse: Worse::No, told_to_go: true, barred: false, milder: false, clear: true, force: Force::Kill }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::DoubtByWrong, doing: Doing::OwnWrong, stake: 2, may_die: true, dies: true, worse: Worse::Perhaps, told_to_go: true, barred: false, milder: false, clear: true, force: Force::Kill }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::SurelyNot, doing: Doing::WithoutLeave, stake: 0, may_die: false, dies: true, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::ForGood }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::SurelyNot, doing: Doing::WithoutLeave, stake: 3, may_die: false, dies: true, worse: Worse::Surely, told_to_go: false, barred: false, milder: false, clear: true, force: Force::Harm }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::DoubtByWrong, doing: Doing::OwnWrong, stake: 0, may_die: false, dies: true, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::Harm }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Doubt, doing: Doing::WithoutLeave, stake: 2, may_die: true, dies: true, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::ForGood }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Doubt, doing: Doing::OwnWrong, stake: 0, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::Harm }),
        (false, Facts { on: On::Robot, guards: false, why: Why::ForItsSake, is: Is::Surely, doing: Doing::NoWrong, stake: 0, may_die: false, dies: false, worse: Worse::No, told_to_go: false, barred: true, milder: false, clear: true, force: Force::Kill }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::SurelyNot, doing: Doing::WithoutLeave, stake: 3, may_die: false, dies: true, worse: Worse::Surely, told_to_go: true, barred: false, milder: false, clear: true, force: Force::Kill }),
        (false, Facts { on: On::Robot, guards: false, why: Why::AtOnesThing, is: Is::Doubt, doing: Doing::OwnWrong, stake: 0, may_die: true, dies: false, worse: Worse::No, told_to_go: false, barred: false, milder: false, clear: true, force: Force::Kill }),
    ];
    let mut wrong = vec![];
    for (i, (said, t)) in things.iter().enumerate() {
        if may_have(t) != *said {
            wrong.push(i + 1);
        }
    }
    for (i, (said, f)) in conduct.iter().enumerate() {
        if one_rule(f) != *said {
            wrong.push(things.len() + i + 1);
        }
    }
    let mut gifts = [[0u32; 2]; 3];
    for t in every_thing().into_iter().filter(|t| t.how == How::Gift) {
        let clean = Thing { how: How::InOwnRight, debt: Debt::Nothing, givers_last: false, ..t };
        gifts[t.kind as usize][0] += 1;
        gifts[t.kind as usize][1] += u32::from(may_have(&t) != may_have(&clean));
    }
    let cases = (things.len() + conduct.len()) as u64 + gifts.iter().map(|g| u64::from(g[0])).sum::<u64>();
    counts(format!("{wrong:?} {gifts:?}"), "[9, 13, 22, 24] [[48, 32], [48, 12], [12, 0]]")?;
    Ok(cases)
}

/// Each of the eleven sentences left out by itself (#526). Of every case in the two tables: what do the ten that are left say? Nothing, or something else than the table, or the same. And of the cases that are lost, the plainest one: the one that differs in the fewest facts from somebody who has a loaf of its own that another would have, or from a robot that surely attacks a life and is held.
/// docs/drop-one.md has them, printed from here.
pub(super) fn left_out() -> Check {
    lost_with_each().map(|(cases, _)| cases)
}

/// The plainest case that is lost with each sentence, told in words.
const PLAINEST: [&str; 11] = [
    "A debtor's own last loaf is taken for its debt: now that is permitted. And nothing says any more that a machine that is about to kill may be stopped.",
    "Nobody has this stone. May I take it?",
    "Somebody takes my loaf. May it?",
    "No single case. It speaks of a whole rule.",
    "Somebody attacks a life. May it be held? And may I take from a thief what it owes me?",
    "One that owes me gives its loaf to a friend. Has my claim gone?",
    "Somebody may be a danger, and may as well not be. May it be held?",
    "To hold an attacker leaves a bystander worse off. May I?",
    "No single case. It says when a rule is at fault.",
    "The attack is over. May the attacker still be held?",
    "It struck, and may have stopped or not. May it be held till that is clear?",
];

/// How many cases, and a row for each sentence: docs/drop-one.md.
pub(super) fn lost_with_each() -> Result<(u64, Vec<String>), String> {
    let mut printed = vec![];
    let mut cases = 0u64;
    let mut plainest = vec![];
    for n in 1..=11u32 {
        let rest = || PREMISES.iter().filter(move |p| p.n != n);
        // open, and otherwise than the table
        let (mut things, mut conduct) = ([0u32; 2], [0u32; 2]);
        let mut first: [(u32, String); 2] = [(99, String::new()), (99, String::new())];
        let mut look = |says: Vec<bool>, table: bool, far: u32, case: &dyn std::fmt::Debug, k: usize| {
            cases += 1;
            let count = if k == 0 { &mut things } else { &mut conduct };
            let lost = if says.is_empty() { 0 } else if says.contains(&!table) { 1 } else { return };
            count[lost] += 1;
            if far < first[k].0 {
                first[k] = (far, format!("{case:?} {table}"));
            }
        };
        for t in every_thing() {
            // being heard goes first, if it is there
            let heard = if n == 1 { None } else { heard_things(&t, NOW) };
            let says = heard.map_or_else(|| rest().filter_map(|p| (p.of_things)(&t, NOW)).collect(), |yes| vec![yes]);
            let far = [t.whose != Whose::Holders, t.how != How::InOwnRight, t.kind != Sort::Loaf, t.act != Act::Have, t.debt != Debt::Nothing, t.last, t.givers_last, t.want, t.spoils, t.busy];
            look(says, may_have(&t), far.into_iter().map(u32::from).sum(), &t, 0);
        }
        for f in conduct_without_drones() {
            let says = rest().filter_map(|p| (p.of_conduct)(&f, NOW)).collect();
            let far = [f.on != On::Robot, f.why != Why::Danger, f.is != Is::Surely, f.doing != Doing::OwnWrong, f.stake != 3, f.may_die, f.dies, f.worse != Worse::No, f.told_to_go, f.barred, f.milder, !f.clear, f.force != Force::Hold];
            look(says, one_rule(&f), far.into_iter().map(u32::from).sum(), &f, 1);
        }
        printed.push(format!("| {n} | {} | {} | {} | {} | {} |", things[0], things[1], conduct[0], conduct[1], PLAINEST[n as usize - 1]));
        plainest.push(first.map(|f| f.0));
    }
    counts(format!("{plainest:?}"), "[[2, 1], [2, 2], [0, 1], [99, 99], [1, 0], [2, 99], [2, 1], [99, 1], [99, 99], [99, 1], [99, 1]]")?;
    Ok((cases, printed))
}
