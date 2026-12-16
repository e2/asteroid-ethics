//! Incapacitation until settlement (premises.md #52), measured (`ae variation custody`).
//!
//! The kernel engine treats goods abstractly: a D's debt is always paid, by its pledge or by seizure from
//! its property, so a D that can't pay never arises there. This model isolates that case. One D, its
//! victims, `h` rounds. In each round a free D aggresses or not: every strategy is a scenario (W5), and the
//! persistent D, which aggresses whenever free, is shown apart. An aggression takes a good worth 1, which D
//! consumes. It is seen with probability 1 - k/10 (k tenths missed). A seen aggression is owed: D pays from
//! its wealth while it has any (by seizure, nothing lost), and otherwise the loss stands and D is unsettled.
//!
//! What happens to an unsettled D is the reading and the victims' choice:
//! - under R7 it is free again after its act: nothing may be held against it;
//! - under R7‴ it may be held (restrained) until it settles. It can't pay, so it settles only by pardon.
//!   Holding costs its victims `c` per round, and they pardon after `t` rounds, or never (until the horizon).
//!
//! The victims' cost is what they lost plus what holding cost them. Prudence picks `t`: a round of holding
//! saves the loss the D would cause if free that round, and costs `c`.

use std::fmt::Write;

/// Expected [aggressions, goods lost, rounds held, repeat aggressions (after the first seen one)] for one
/// strategy, from round `r` on.
#[allow(clippy::too_many_arguments)]
fn go(h: usize, r: usize, strat: u32, missed: u32, t: usize, held: usize, wealth: u32, seen_before: bool) -> [f64; 4] {
    if r == h {
        return [0.0; 4];
    }
    if held > 0 {
        // held this round; pardoned when its term runs out
        let mut v = go(h, r + 1, strat, missed, t, held - 1, wealth, seen_before);
        v[2] += 1.0;
        return v;
    }
    if strat >> r & 1 == 0 {
        return go(h, r + 1, strat, missed, t, 0, wealth, seen_before);
    }
    let repeat = if seen_before { 1.0 } else { 0.0 };
    let p_miss = missed as f64 / 10.0;
    // missed: the loss stands, D stays free
    let mut miss = go(h, r + 1, strat, missed, t, 0, wealth, seen_before);
    miss[1] += 1.0;
    // seen: D pays if it can; otherwise the loss stands and D is held for t rounds
    let mut seen = if wealth > 0 {
        go(h, r + 1, strat, missed, t, 0, wealth - 1, true)
    } else {
        let mut v = go(h, r + 1, strat, missed, t, t, wealth, true);
        v[1] += 1.0;
        v
    };
    for v in [&mut miss, &mut seen] {
        v[0] += 1.0;
        v[3] += repeat;
    }
    std::array::from_fn(|i| p_miss * miss[i] + (1.0 - p_miss) * seen[i])
}

/// The average over every strategy, and the persistent D's.
fn measure(h: usize, missed: u32, t: usize, wealth: u32) -> ([f64; 4], [f64; 4]) {
    let n = 1u32 << h;
    let mut avg = [0.0; 4];
    for s in 0..n {
        let v = go(h, 0, s, missed, t, 0, wealth, false);
        for i in 0..4 {
            avg[i] += v[i] / n as f64;
        }
    }
    (avg, go(h, 0, n - 1, missed, t, 0, wealth, false))
}

/// `ae variation custody`
pub fn custody(h: usize) -> String {
    let mut out = format!("incapacitation until settlement (#52): one D, h={h}; each round a free D aggresses or not (every strategy a\n");
    out += "scenario; the persistent D aggresses whenever free). An aggression takes a good worth 1, which D consumes.\n";
    out += "Seen, it is owed: D pays from its wealth while it has any, else the loss stands and D is unsettled. Under\n";
    out += "R7 an unsettled D is free after its act; under R7‴ it may be held until it settles, and since it can't pay,\n";
    out += "until its victims pardon it, after t rounds. Holding costs the victims c a round.\n";
    let ts: [(String, usize); 5] = [("R7: free after its act".into(), 0), ("R7‴, pardon after 1".into(), 1), ("R7‴, pardon after 2".into(), 2), ("R7‴, pardon after 3".into(), 3), ("R7‴, held to the horizon".into(), h)];
    let cs = [0.1, 0.25, 0.5, 0.75, 1.0];
    for (missed, wealth) in [(1u32, 0u32), (5, 0), (1, 2)] {
        writeln!(out, "\n{}% of aggressions missed, D's wealth {wealth}{}:", missed * 10, if wealth == 0 { " (it can't pay)" } else { "" }).unwrap();
        writeln!(out, "  {:<26} {:>6} {:>6} {:>6} {:>7}   victims' cost at c = {}", "every strategy", "acts", "lost", "held", "repeats", cs.map(|c| format!("{c}")).join(", ")).unwrap();
        let rows: Vec<(String, [f64; 4], [f64; 4])> = ts.iter().map(|(name, t)| {
            let (a, p) = measure(h, missed, *t, wealth);
            (name.clone(), a, p)
        }).collect();
        for which in 0..2 {
            if which == 1 {
                writeln!(out, "  the persistent D").unwrap();
            }
            let costs_of = |v: &[f64; 4]| -> Vec<f64> { cs.iter().map(|c| v[1] + c * v[2]).collect() };
            for (name, a, p) in &rows {
                let v = if which == 0 { a } else { p };
                let costs = costs_of(v);
                writeln!(out, "    {name:<24} {:>6.3} {:>6.3} {:>6.3} {:>7.3}   {}", v[0], v[1], v[2], v[3], costs.iter().map(|x| format!("{x:.3}")).collect::<Vec<_>>().join("  ")).unwrap();
            }
            // the cheapest policies at each c: one, several (named), or every one alike
            let best: Vec<String> = (0..cs.len())
                .map(|i| {
                    let all: Vec<(String, f64)> = rows.iter().map(|(name, a, p)| (name.clone(), costs_of(if which == 0 { a } else { p })[i])).collect();
                    let min = all.iter().map(|x| x.1).fold(f64::MAX, f64::min);
                    let at: Vec<&str> = all.iter().filter(|x| x.1 <= min + 1e-9).map(|x| x.0.as_str()).collect();
                    if at.len() == all.len() { "a tie (every t costs the same)".to_string() } else { at.join(" or ") }
                })
                .collect();
            writeln!(out, "    least cost: {}", cs.iter().zip(&best).map(|(c, b)| format!("c={c}: {b}")).collect::<Vec<_>>().join("; ")).unwrap();
        }
    }
    out += "\nA D that can pay is held for nothing: it settles at once, and holding never starts. For one that can't, a\n";
    out += "round of holding prevents the loss it would cause if free that round, and costs c. So prudence holds it\n";
    out += "while c is below the chance it aggresses in a free round, times what an aggression costs its victims: for\n";
    out += "the persistent D that is the whole good (hold to the horizon whenever c < 1), for the average over every\n";
    out += "strategy about half. Under R7 there is no choice: the D is free after each act and every repeat is lost.\n";
    out += "Holding never recovers a loss; it prevents the next. Missing more acts weakens it, since only a seen act\n";
    out += "can start a hold. A D with some wealth is held only once it runs out. The model is corroboration: it\n";
    out += "measures prudence under R7‴, it selects no reading.\n";
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn holding_prevents_repeats_and_a_payer_is_never_held() {
        let h = 6;
        let (free, _) = measure(h, 1, 0, 0);
        let (held, _) = measure(h, 1, h, 0);
        assert!(held[3] < free[3] && held[1] < free[1]);
        assert_eq!(free[2], 0.0);
        // with wealth for every act, nothing is held and nothing seen is lost
        let (_, p) = measure(h, 0, h, h as u32);
        assert_eq!((p[1], p[2]), (0.0, 0.0));
    }

    #[test]
    fn persistent_d_held_to_the_horizon_while_c_below_one() {
        let h = 6;
        let (_, free) = measure(h, 1, 0, 0);
        let (_, held) = measure(h, 1, h, 0);
        for c in [0.25, 0.5, 0.9] {
            assert!(held[1] + c * held[2] < free[1] + c * free[2]);
        }
        assert!(held[1] + 1.1 * held[2] > free[1] + 1.1 * free[2]);
    }
}
