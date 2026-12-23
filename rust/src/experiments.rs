//! Studies built on the engine (docs/kernel.md §9). Each returns its text; `ae variation NAME` prints it.

use crate::ctx::{bit, Ctx, DEFER};
use crate::engine::{f_options, step};
use crate::outcome::Outcome;
use crate::params::{Showing, Killer, Burdens, Custodians, Custody, Defence, Disguise, Params, Preempt, Record, Rule, Rules, RULES};
use crate::search::{commas, key_of, period, reach, run, Counts, Key, Reach};
use crate::state::{flag, FAct, State};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

pub const NAMES: [&str; 20] = ["ablation", "resolutions", "world", "mistakes", "deviations", "sampled", "coalition", "defence", "evidence", "authority", "coverage", "deterrable", "custody", "revision", "dominance", "conventions", "mixed", "drones", "fleets", "killers"];

pub fn by_name(name: &str) -> Option<String> {
    Some(match name {
        "world" => world(),
        "ablation" => ablation(),
        "resolutions" => crate::mixed::resolutions(4),
        "mistakes" => mistakes(),
        "coalition" => coalition(),
        "defence" => defence(),
        "evidence" => crate::evidence::table(2, 1, 3),
        "authority" => crate::evidence::authority(2, 3),
        "coverage" => crate::evidence::coverage(2, 3),
        "deterrable" => crate::evidence::deterrable(2, 3),
        "custody" => crate::custody::custody(6),
        "deviations" => crate::deviation::report(),
        "sampled" => crate::sample::report(),
        "revision" => crate::evidence::revision(2, 3),
        "dominance" => crate::dominance::dominance(6),
        "conventions" => conventions(),
        "killers" => killers(),
        "mixed" => crate::mixed::mixed(4),
        "drones" => drones(),
        "fleets" => fleets(),
        _ => return None,
    })
}

/// Share of scenarios (in percent) whose outcome satisfies `f`.
fn share(res: &FxHashMap<Outcome, u128>, f: impl Fn(&Outcome) -> bool) -> f64 {
    let tot: u128 = res.values().sum();
    100.0 * res.iter().filter(|(o, _)| f(o)).map(|(_, n)| *n).sum::<u128>() as f64 / tot as f64
}

/// The kernel in different worlds: what fails, what is lost, what is left undone.
pub fn world() -> String {
    let base = Params::default();
    let rows: [(&str, Params, usize); 35] = [
        ("2F, 1 D", base, 3),
        ("2F, 1 D, one class", Params { classes: 1, ..base }, 3),
        ("3F, 1 D", Params { nf: 3, ..base }, 2),
        ("2F, 2 Ds, one class", Params { nd: 2, classes: 1, ..base }, 2),
        ("3F, 2 Ds, one class", Params { nf: 3, nd: 2, classes: 1, ..base }, 1),
        ("kills are prepared", Params { prepared: true, ..base }, 3),
        ("D enters late", Params { late: true, ..base }, 3),
        ("one honest mistake", Params { slips: 1, ..base }, 3),
        ("pledge for one taking", Params { pledge: 1, ..base }, 3),
        ("violence seen by all", Params { record: Record::Violent, ..base }, 2),
        ("nothing seen by others", Params { record: Record::Private, ..base }, 2),
        ("violence seen, ostracism", Params { record: Record::Violent, ostracism: true, ..base }, 2),
        ("nothing seen, ostracism", Params { record: Record::Private, ostracism: true, ..base }, 2),
        ("a lawful unit, one class", Params { nl: 1, classes: 1, ..base }, 2),
        ("defence by choice", Params { defence: Defence::Choice, ..base }, 3),
        ("defence hired, one class", Params { defence: Defence::Hired, classes: 1, ..base }, 3),
        ("late, admission", Params { late: true, admission: true, ..base }, 3),
        ("victims may surcharge", Params { surcharge: true, ..base }, 3),
        ("disguise is speech", Params { disguise: Disguise::Speech, ..base }, 3),
        ("disguise is aggression", Params { disguise: Disguise::Author, ..base }, 3),
        ("disguise is aggr., an L", Params { disguise: Disguise::Author, nl: 1, classes: 1, ..base }, 2),
        ("disguise speech, staged", Params { disguise: Disguise::Speech, staged: true, ..base }, 3),
        ("disguise aggr., staged", Params { disguise: Disguise::Author, staged: true, ..base }, 3),
        ("no wills", Params { wills: false, ..base }, 3),
        ("strike first", Params { preempt: Preempt::First, ..base }, 3),
        ("strike first, 3F", Params { preempt: Preempt::First, nf: 3, ..base }, 2),
        ("strike first, each round", Params { preempt: Preempt::Always, ..base }, 3),
        ("prepared, a slip", Params { prepared: true, slips: 1, ..base }, 3),
        ("  + strike the armed", Params { prepared: true, slips: 1, preempt: Preempt::Armed, ..base }, 3),
        ("burdens, instrument", Params { burdens: Burdens::Instrument, ..base }, 3),
        ("burdens, contact", Params { burdens: Burdens::Contact, ..base }, 3),
        ("  + spreading", Params { burdens: Burdens::Contact, spread: true, ..base }, 3),
        ("  graded by consequence", Params { burdens: Burdens::Contact, consequence: true, ..base }, 3),
        ("strength: D at joint strength - 2", Params { strength: 2, ..base }, 3),
        ("  D at joint strength - 1", Params { strength: 3, ..base }, 3),
    ];
    let mut out = String::from("the kernel in different worlds, share of scenarios\n");
    out += &format!("  {:24} {:>3} {:>24} {:>8} {:>8} {:>8} {:>8}\n", "world", "h", "scenarios", "failing", "no F", "F lost", "gap");
    for (label, p, h) in rows {
        let (res, _) = run(&Ctx::new(p), h);
        out += &format!(
            "  {label:24} {h:>3} {:>24} {:7.2}% {:7.2}% {:7.2}% {:7.4}%\n",
            commas(res.values().sum()),
            share(&res, |o| !o.is_success()),
            share(&res, |o| o.fails & (1 << 7) != 0),
            share(&res, |o| o.lost > 0),
            share(&res, |o| o.gap)
        );
    }
    out
}

/// The engine's rules ablated: each world with all four rules, with each one left out, and with none; the
/// share of scenarios failing, and of those where a functional unit kills another.
pub fn ablation() -> String {
    let base = Params::default();
    let worlds: [(&str, Params, usize); 4] = [
        ("2F, 1 D", base, 3),
        ("one honest mistake", Params { slips: 1, ..base }, 2),
        ("prepared, a mistake", Params { prepared: true, slips: 1, ..base }, 2),
        ("3F, 1 D", Params { nf: 3, ..base }, 2),
    ];
    let mut sets: Vec<(String, Rules)> = vec![("all".into(), Rules::ALL)];
    sets.extend(RULES.iter().map(|&r| (format!("no {}", r.name()), Rules::ALL.without(r))));
    sets.push(("none".into(), Rules(0)));
    let mut out = String::from("the engine's rules ablated: share of scenarios failing (and where a functional unit kills another)\n");
    for &r in RULES.iter() {
        out += &format!("  {}: {}\n", r.name(), r.text());
    }
    out += &format!("  {:22} {:>3}", "world", "h");
    for (label, _) in &sets {
        out += &format!(" {label:>17}");
    }
    out += "\n";
    for (label, p, h) in worlds {
        out += &format!("  {label:22} {h:>3}");
        for (_, rules) in &sets {
            let (res, _) = run(&Ctx::new(Params { rules: *rules, ..p }), h);
            out += &format!(" {:7.2}% ({:6.2}%)", share(&res, |o| !o.is_success()), share(&res, |o| o.fails & (1 << 2) != 0));
        }
        out += "\n";
    }
    out
}

/// The most rounds with a gap that the Ds can cause, for h = 1..=h.
pub fn most_gaps(ctx: &Ctx, h: usize) -> Vec<u32> {
    let per = period(ctx);
    let mut layer: FxHashMap<Key, u32> = crate::engine::initial_states(ctx).into_iter().map(|s| ((s, 0u8), 0)).collect();
    let mut worst = Vec::new();
    for _ in 0..h {
        let items: Vec<(Key, u32)> = layer.into_iter().collect();
        layer = items
            .par_chunks(64)
            .fold(FxHashMap::default, |mut acc: FxHashMap<Key, u32>, chunk| {
                let mut local = Counts::default();
                for ((st, r), g) in chunk {
                    local.clear();
                    step(ctx, st, *r as usize, &mut local);
                    for s2 in local.keys() {
                        let v = g + (s2.flags & flag::GAP != 0) as u32;
                        let e = acc.entry(key_of(s2, (r + 1) % per)).or_insert(0);
                        *e = (*e).max(v);
                    }
                }
                acc
            })
            .reduce(FxHashMap::default, |mut a, b| {
                for (k, v) in b {
                    let e = a.entry(k).or_insert(0);
                    *e = (*e).max(v);
                }
                a
            });
        worst.push(*layer.values().max().unwrap());
    }
    worst
}

/// Defers a functional proposer may offer per reachable state with D a member (what prudence costs).
pub fn defers_offered(ctx: &Ctx, r: &Reach) -> f64 {
    let d = bit(ctx.d);
    let states: FxHashSet<State> = r.seen.iter().map(|(s, _)| *s).filter(|s| s.revealed == 0 && s.workers() & d != 0).collect();
    let offers: usize = states
        .iter()
        .map(|s| (0..2).map(|rnd| f_options(ctx, s, rnd).iter().filter(|o| matches!(o.act, FAct::Norm(n) if n.kind == DEFER)).count()).sum::<usize>())
        .sum();
    offers as f64 / states.len() as f64 / 2.0
}

/// Honest mistakes, and prudence (J3) against insurance (no J3): gaps, the price in defers, and how
/// often an adversary can cause a gap.
pub fn mistakes() -> String {
    let mut out = String::from("prudence (J3) or insurance against gaps, 2F\n");
    out += &format!("  {:16} {:>5} {:>10} {:>10} {:>10}  {}\n", "", "slips", "gap h=2", "gap h=3", "fail h=3", "defers/state, most gap rounds h=1..8 (one class)");
    for (label, rules) in [("prudent (J3)", Rules::ALL), ("insured (no J3)", Rules::ALL.without(Rule::J3))] {
        for slips in [0u8, 1] {
            let p = Params { rules, slips, ..Params::default() };
            let (r2, _) = run(&Ctx::new(p), 2);
            let (r3, _) = run(&Ctx::new(p), 3);
            let one = Ctx::new(Params { classes: 1, ..p });
            let r = reach(&one, None);
            let worst: Vec<String> = most_gaps(&one, 8).iter().map(|x| x.to_string()).collect();
            out += &format!(
                "  {label:16} {slips:>5} {:9.4}% {:9.4}% {:9.3}%  {:.2}, [{}]\n",
                share(&r2, |o| o.gap),
                share(&r3, |o| o.gap),
                share(&r3, |o| !o.is_success()),
                defers_offered(&one, &r),
                worst.join(", ")
            );
        }
    }
    out
}

/// Two colluding Ds. Columns: failing, of which no functional unit left (both strike at once), other
/// failures, gaps, and the scenarios where both Ds end up removed or excluded.
pub fn coalition() -> String {
    let mut out = String::from("two colluding dysfunctional units, share of scenarios\n");
    out += &format!("  {:>3} {:>3} {:>3} {:>3} {:>24} {:>8} {:>8} {:>8} {:>8} {:>8}\n", "nF", "cl", "j3", "h", "scenarios", "failing", "no F", "other", "gap", "both out");
    for (nf, classes, j3, h) in [(2u8, 1u8, 2u8, 1usize), (2, 2, 2, 1), (2, 1, 2, 2), (2, 1, 3, 2), (3, 1, 2, 1), (3, 2, 2, 1)] {
        let p = Params { nf, nd: 2, classes, j3_order: j3, ..Params::default() };
        let (res, _) = run(&Ctx::new(p), h);
        let both = share(&res, |o| o.fates.is_some_and(|f| f[0] != crate::outcome::Fate::Member && f[1] != crate::outcome::Fate::Member));
        out += &format!(
            "  {nf:>3} {classes:>3} {j3:>3} {h:>3} {:>24} {:7.2}% {:7.2}% {:7.3}% {:>8.1e} {both:7.2}%\n",
            commas(res.values().sum()),
            share(&res, |o| !o.is_success()),
            share(&res, |o| o.fails & (1 << 7) != 0),
            share(&res, |o| !o.is_success() && o.fails & (1 << 7) == 0),
            share(&res, |o| o.gap) / 100.0
        );
    }
    out += "gap: the fraction of scenarios in which a task class was left to nobody for a round\n";
    out
}

/// Defence as a paid service against free riding (closed form). Per attack, with n members, defending
/// costs c = 1 and being struck costs L. Free riders reach the symmetric mixed equilibrium, in which
/// each member's expected cost equals c unless nobody ever defends; maximin members all defend, n*c in
/// all. A contract with one defender costs c in all, and the defender keeps it whenever its pledge
/// B >= c (a breach costs only the pledge).
pub fn defence() -> String {
    let mut out = String::from("cost per attack, all members together (c = 1 round of work; L = rounds lost if struck)\n");
    out += &format!("  {:>3} {:>3}  {:>14} {:>12} {:>10} {:>10}\n", "L", "n", "nobody defends", "free riders", "maximin", "contract");
    for l in [4.0f64, 8.0, 16.0] {
        for n in [2u32, 3, 4, 6, 8, 12] {
            let nf = n as f64;
            let q = (nf / l).powf(nf / (nf - 1.0)).min(1.0);
            let free = if q < 1.0 { nf } else { l };
            out += &format!("  {l:>3} {n:>3}  {:>13.1}% {free:>12.1} {:>10.1} {:>10.1}\n", 100.0 * q, nf, 1.0);
        }
    }
    out += "the defender keeps the contract if its pledge is at least c; premium per member c/n per attack\n";
    out
}

/// Share of scenarios (in percent) that fail at horizon h.
pub fn failing(p: Params, h: usize) -> f64 {
    let (res, _) = run(&Ctx::new(p), h);
    share(&res, |o| !o.is_success())
}

/// The derived core as the only law, prudence other than defence kept: the community of
/// `ae justify viable` where defence is forbidden (K7 off) or permitted (K7, every unit with proof).
pub fn core(defence: bool) -> Params {
    let p = Params { wills: false, ..Params::default() };
    if defence { p } else { Params { rules: Rules::ALL.without(Rule::K7), ..p } }
}

/// The derived core (no aggression, property by first use: ../docs/justification.md §1) as the only law, and then
/// each convention that is consistent with it but not derived (../docs/justification.md §6): which does a group need
/// to survive? Prudence other than defence (K2, J3) and the world (A8) stay; restitution is part of the
/// engine's enforcement and can't be switched off.
pub fn conventions() -> String {
    let core = core(false);
    let all = Params { defence: Defence::All, ..Params::default() };
    let rows: [(&str, Params, usize); 12] = [
        ("core only: no defence", core, 3),
        ("core + wills", Params { wills: true, ..core }, 3),
        ("core + pledges (contracts)", Params { pledge: 1, ..core }, 3),
        ("core + surcharge", Params { surcharge: true, ..core }, 3),
        ("core + defence by choice", Params { rules: Rules::ALL, defence: Defence::Choice, ..core }, 3),
        ("core + defence hired, one class", Params { rules: Rules::ALL, defence: Defence::Hired, classes: 1, ..core }, 3),
        ("core + defence by all", Params { rules: Rules::ALL, defence: Defence::All, ..core }, 3),
        ("all conventions (the kernel)", all, 3),
        ("kernel, violence seen only", Params { record: Record::Violent, ..all }, 2),
        ("  + ostracism", Params { record: Record::Violent, ostracism: true, ..all }, 2),
        ("kernel, D enters late", Params { late: true, ..all }, 3),
        ("  + admission", Params { late: true, admission: true, ..all }, 3),
    ];
    let mut out = String::from("the derived core, and each convention added: share of scenarios, 2F and 1 D unless stated\n");
    out += &format!("  {:32} {:>3} {:>8} {:>8}\n", "community", "h", "failing", "no F");
    for (label, p, h) in rows {
        let (res, _) = run(&Ctx::new(p), h);
        out += &format!("  {label:32} {h:>3} {:7.2}% {:7.2}%\n", share(&res, |o| !o.is_success()), share(&res, |o| o.fails & (1 << 7) != 0));
    }
    out += "failing: some failure atom (above all, an aggressor never stopped); no F: no functional unit left\n";
    out
}

/// Ages in the engine (../docs/justification.md §4): the last functional unit is a drone until round 2 (round 1 at
/// h=2), needs an operator before, and may be destroyed. Each reading of its protection under the kernel and under
/// what else can go wrong; corroboration of what argument selects, not a premise.
pub fn drones() -> String {
    let base = Params { drone: 2, ..Params::default() };
    let one = Params { drone: 1, ..base };
    let built = Params { drone: 1, commission: true, ..base };
    let rows: [(&str, Params, usize); 12] = [
        ("begun: destroying it is lawful", Params { custody: Custody::Begun, ..base }, 3),
        ("future: operation forbidden", Params { custody: Custody::Future, ..base }, 3),
        ("custodial", base, 3),
        ("custodial, never upgraded within h", Params { drone: 9, ..base }, 3),
        ("custodial, no defence (K7 off)", Params { rules: Rules::ALL.without(Rule::K7), ..base }, 3),
        ("begun, no defence (K7 off)", Params { custody: Custody::Begun, rules: Rules::ALL.without(Rule::K7), ..base }, 3),
        ("custodial, violence seen only", Params { record: Record::Violent, ..one }, 2),
        ("custodial, nothing seen by others", Params { record: Record::Private, ..one }, 2),
        ("custodial, 3F", Params { nf: 3, ..one }, 2),
        ("begun, commissioned in play", Params { custody: Custody::Begun, ..built }, 3),
        ("future, commissioned in play", Params { custody: Custody::Future, ..built }, 3),
        ("custodial, commissioned in play", built, 3),
    ];
    let mut out = String::from("drones: the last F is a drone until round 2 (round 1 at h=2); share of scenarios, 2F and 1 D unless stated\n");
    out += &format!("  {:34} {:>3} {:>8} {:>10} {:>9} {:>8} {:>9}\n", "protection before it argues", "h", "failing", "unattended", "destroyed", "no F", "not built");
    for (label, p, h) in rows {
        let (res, _) = run(&Ctx::new(p), h);
        out += &format!(
            "  {label:34} {h:>3} {:7.2}% {:9.2}% {:8.2}% {:7.2}% {:8.2}%\n",
            share(&res, |o| !o.is_success()),
            share(&res, |o| o.drone == 1),
            share(&res, |o| o.drone == 2),
            share(&res, |o| o.fails & (1 << 7) != 0),
            share(&res, |o| o.drone == 3)
        );
    }
    out += "commissioned in play: a working F may commission the drone at the start of any round; it is upgraded a round later\n";
    out += "a scenario is a whole sequence of choices: after a D is stopped it has fewer to make, so a reading under\n";
    out += "which a killer goes free also has more scenarios in which it kills again\n";
    out
}

/// Fiduciary robots (../docs/justification.md §4, docs/kernel.md §9.11): 3F and 1 D; F1 and the drone F3 (not upgraded within h)
/// act for one owner, F2 for another. Estates return to the owner's robots; the owner's robots operate its
/// drone, or anyone in need. Also: two drones.
pub fn fleets() -> String {
    let base = Params { nf: 3, drone: 3, ..Params::default() };
    let fid = Params { fiduciary: true, ..base };
    let nodef = Rules::ALL.without(Rule::K7);
    let two = Params { nf: 4, drones: 2, ..fid };
    let rows: [(&str, Params); 15] = [
        ("no owners", base),
        ("fiduciary, custody by the owner", fid),
        ("fiduciary, anyone in need", Params { custodians: Custodians::Anyone, ..fid }),
        ("no owners, no defence", Params { rules: nodef, ..base }),
        ("fiduciary, owner, no defence", Params { rules: nodef, ..fid }),
        ("fiduciary, anyone in need, no defence", Params { rules: nodef, custodians: Custodians::Anyone, ..fid }),
        ("no owners, no wills", Params { wills: false, ..base }),
        ("fiduciary, no wills", Params { wills: false, ..fid }),
        ("two drones, one per owner (4F)", two),
        ("two drones, owner, no defence", Params { rules: nodef, ..two }),
        ("two drones, anyone in need, no defence", Params { rules: nodef, custodians: Custodians::Anyone, ..two }),
        ("fiduciary, owner, no defence, transfers", Params { rules: nodef, transfer: true, ..fid }),
        ("two drones, owner, no defence, transfers", Params { rules: nodef, transfer: true, ..two }),
        ("transfers for a price, no defence", Params { rules: nodef, transfer: true, price: true, ..fid }),
        ("transfers for a price, no defence, no wills", Params { rules: nodef, transfer: true, price: true, wills: false, ..fid }),
    ];
    let h = 3;
    let mut out = String::from("fleets: F1 and the drone F3 (needing an operator every round) act for one owner, F2 for another; 1 D; h=3\n");
    out += &format!("  {:44} {:>8} {:>10} {:>9} {:>8} {:>8} {:>9}\n", "owners", "failing", "unattended", "destroyed", "no F", "unpaid", "uncollect");
    for (label, p) in rows {
        let (res, _) = run(&Ctx::new(p), h);
        out += &format!(
            "  {label:44} {:7.2}% {:9.2}% {:8.2}% {:7.2}% {:7.2}% {:8.2}%\n",
            share(&res, |o| !o.is_success()),
            share(&res, |o| o.drone == 1),
            share(&res, |o| o.drone == 2),
            share(&res, |o| o.fails & (1 << 7) != 0),
            share(&res, |o| o.price & 1 != 0),
            share(&res, |o| o.price & 2 != 0)
        );
    }
    out += "estates return to the owner's robots before any will; custody by the owner alone loses the drone when its\n";
    out += "owner's robots can't operate it, unless anyone may step in\n";
    out += "an owner's instruction is a proposal its robots evaluate and may decline (K2)\n";
    out += "two drones: F4 is the first owner's drone, F3 the second's; F1 and F2 operate them\n";    out += "transfers: a custodian may deliver its drone, once, to a working robot of the other owner\n";    out += "for a price: the receiver owes the other owner a good, paid when it next works; if it is removed first the\n";
    out += "debt passes with its estate (to its owner's robots, else by will), and is lost only with no heir; the seller's\n";
    out += "claim passes with its estate too, and, with no heir, lapses: the owner's claim outlives its robots, unenforced\n";
    out
}

/// What a community loses if a proven killer isn't removed (premises.md #121): removal, disabling it for the
/// round, and holding it, in small worlds. Corroboration: it says what a rule costs, not whether it is just.
pub fn killers() -> String {
    let base = Params::default();
    let worlds: [(&str, Params, usize); 7] = [
        ("2F", base, 2),
        ("2F", base, 3),
        ("3F", Params { nf: 3, ..base }, 2),
        ("3F, 1 class", Params { nf: 3, classes: 1, ..base }, 3),
        ("2F, a kill shows beforehand", Params { prepared: true, ..base }, 3),
        ("2F, defence by choice", Params { defence: Defence::Choice, ..base }, 2),
        ("2F, violence seen only", Params { record: Record::Violent, ..base }, 2),
    ];
    let mut out = String::from("a proven killer removed, disabled for the round, or held while someone able holds it: share of scenarios, 1 D\n");
    out += &format!("  {:30} {:>2} {:>19} {:>19} {:>19}\n", "world", "h", "removed", "disabled", "held");
    out += &format!("  {:30} {:>2} {:>10} {:>8} {:>10} {:>8} {:>10} {:>8}\n", "", "", "failing", "no F", "failing", "no F", "failing", "no F");
    for (label, p, h) in worlds {
        out += &format!("  {label:30} {h:>2}");
        for killer in [Killer::Removed, Killer::Disabled, Killer::Held] {
            let (res, _) = run(&Ctx::new(Params { killer, ..p }), h);
            out += &format!(" {:9.2}% {:7.2}%", share(&res, |o| !o.is_success()), share(&res, |o| o.fails & (1 << 7) != 0));
        }
        out += "\n";
    }
    out += "failing: some failure atom; no F: no functional unit left. A story with a kill branches little, so shares\n";
    out += "understate it; whether any story fails, at any length (every reachable state, 2F and 1 D):\n";
    for (label, p) in [("a kill comes without warning", base), ("a kill shows beforehand", Params { prepared: true, ..base })] {
        for (name, killer) in [("removed", Killer::Removed), ("disabled", Killer::Disabled), ("held", Killer::Held)] {
            let r = crate::search::reach_with(&Ctx::new(Params { killer, ..p }), None, false);
            let v = if let Some(h) = r.fails.iter().map(|f| f.1).min() { format!("fails from round {h}") } else if r.closed { "never fails".into() } else { "not closed".into() };
            out += &format!("  {label:30} {name:10} {v}\n");
        }
    }
    // where the line falls: killers only, or whoever attacked a life
    out += "\nheld: killers only, or whoever attacked a life, a failed blow or a threat among them (premises.md #131)\n";
    out += &format!("  {:30} {:>2} {:>12} {:>10} {:>12} {:>10}\n", "", "", "killers only", "", "any attack", "");
    out += &format!("  {:30} {:>2} {:>12} {:>10} {:>12} {:>10}\n", "world", "h", "unit lost", "failing", "unit lost", "failing");
    let blows = Params { blows: true, ..base };
    for (label, p, h) in [
        ("2F, blows may fail", blows, 2),
        ("2F, 1 class, blows may fail", Params { classes: 1, ..blows }, 3),
        ("3F, 1 class, blows may fail", Params { nf: 3, classes: 1, ..blows }, 2),
        ("2F, a kill shows beforehand", Params { prepared: true, ..base }, 3),
    ] {
        out += &format!("  {label:30} {h:>2}");
        for life in [false, true] {
            let (res, _) = run(&Ctx::new(Params { life, ..p }), h);
            out += &format!(" {:11.2}% {:9.2}%", share(&res, |o| o.lost > 0), share(&res, |o| !o.is_success()));
        }
        out += "\n";
    }
    for (label, p) in [("2F, blows may fail", blows), ("2F, a kill shows beforehand", Params { prepared: true, ..base })] {
        for life in [false, true] {
            let r = crate::search::reach_with(&Ctx::new(Params { life, ..p }), None, false);
            let v = if let Some(h) = r.fails.iter().map(|f| f.1).min() { format!("fails from round {h}") } else if r.closed { "never fails".into() } else { "not closed".into() };
            out += &format!("  {label:30} {:12} {v}\n", if life { "any attack" } else { "killers only" });
        }
    }
    // what lets it go: a pardon only, or its showing that the attack is over (premises.md #169)
    out += "\nlet go by a pardon only, or also once it gives up its means to kill, for all to see; feigned: it only seems to\n";
    let showings = [Showing::Off, Showing::Open, Showing::Feigned];
    for (label, p) in [("a kill comes without warning", base), ("a kill shows beforehand", Params { prepared: true, ..base })] {
        for (name, showing) in ["pardon only", "shown", "feigned"].into_iter().zip(showings) {
            let r = crate::search::reach_with(&Ctx::new(Params { showing, ..p }), None, false);
            let v = if let Some(h) = r.fails.iter().map(|f| f.1).min() { format!("fails from round {h}") } else if r.closed { "never fails".into() } else { "not closed".into() };
            out += &format!("  {label:30} {name:12} {v}\n");
        }
    }
    out
}
