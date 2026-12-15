//! A dominant aggressor (issue 005, docs/kernel.md §9.13): where does defence stop working?
//!
//! The kernel assumes force works (W4) and that aggressors are few (W5). Here force works only with enough
//! strength. Each functional unit has strength 1 plus the goods it holds; the D has an initial strength plus
//! the goods it has taken. Each round the D may try to take a good from one functional unit. It succeeds if
//! it is stronger than that unit alone. A taking, or an attempt, is an aggression, and it is answered `lag`
//! rounds later by the units that defend: all functional units (anyone may stop an aggression, #36) or the
//! victim only. They stop the D, returning what it took, if their strength together is at least the D's.
//! The degree of force is the same whoever joins: one restraint, applied with joint capacity. So a coalition
//! is one response, not several added up (the reading under which #36's "one responder at a time" bounds
//! degrees, not capacity). The D is *dominant* once it is stronger than all functional units together: then
//! nothing can stop it. Every strategy of the D (a target or none in each round) is a scenario.

#[derive(Clone, Copy, PartialEq)]
pub enum Defenders {
    All,
    Victim,
}

/// The outcome of one strategy: the D is stopped, becomes dominant, or neither by the horizon.
#[derive(Clone, Copy, PartialEq)]
enum End {
    Stopped,
    Dominant,
    Open,
}

fn play(nf: usize, goods: u32, d0: u32, defenders: Defenders, lag: usize, plan: &[usize]) -> End {
    let mut held = vec![goods; nf];
    let mut taken = vec![0u32; nf];
    let mut d = d0;
    // pending answers: (round due, victim)
    let mut pending: Vec<(usize, usize)> = vec![];
    for (rnd, &t) in plan.iter().enumerate() {
        if t < nf {
            if d > 1 + held[t] && held[t] > 0 {
                held[t] -= 1;
                taken[t] += 1;
                d += 1;
            }
            pending.push((rnd + lag, t));
        }
        let total: u32 = held.iter().map(|g| 1 + g).sum();
        if d > total {
            return End::Dominant;
        }
        for &(_, v) in pending.iter().filter(|(due, _)| *due == rnd) {
            let strength = match defenders {
                Defenders::All => total,
                Defenders::Victim => 1 + held[v],
            };
            if strength >= d {
                return End::Stopped;
            }
        }
        pending.retain(|(due, _)| *due > rnd);
    }
    End::Open
}

/// Shares of the D's strategies (in percent) that end dominant and that end stopped.
fn shares(nf: usize, goods: u32, d0: u32, defenders: Defenders, lag: usize, h: usize) -> (f64, f64) {
    let (mut dom, mut stop, mut n) = (0u64, 0u64, 0u64);
    let mut plan = vec![0usize; h];
    loop {
        match play(nf, goods, d0, defenders, lag, &plan) {
            End::Dominant => dom += 1,
            End::Stopped => stop += 1,
            End::Open => {}
        }
        n += 1;
        let mut i = 0;
        while i < h {
            plan[i] += 1;
            if plan[i] <= nf {
                break;
            }
            plan[i] = 0;
            i += 1;
        }
        if i == h {
            break;
        }
    }
    (100.0 * dom as f64 / n as f64, 100.0 * stop as f64 / n as f64)
}

/// `ae variation dominance`.
pub fn dominance(h: usize) -> String {
    let mut out = format!("dominance: a D that grows by taking, h={h}; strength: 1 per unit plus 1 per good held; share of D's\n");
    out += "strategies that make it dominant (stronger than all functional units together) and that get it stopped\n";
    out += &format!("  {:>2} {:>5} {:>3}  {:>5} | {:>17} | {:>17} | {:>17}\n", "F", "goods", "D", "", "all, at once", "all, a round late", "victim only");
    out += &format!("  {:>2} {:>5} {:>3}  {:>5} | {:>8} {:>8} | {:>8} {:>8} | {:>8} {:>8}\n", "", "", "", "total", "dominant", "stopped", "dominant", "stopped", "dominant", "stopped");
    for nf in [2usize, 3, 4] {
        for goods in [1u32, 2] {
            let total = nf as u32 * (1 + goods);
            let mut ds = vec![2u32, 2 + goods, total - 4, total - 3, total - 2, total - 1];
            ds.retain(|&d| d >= 2);
            ds.sort_unstable();
            ds.dedup();
            for d0 in ds {
                let mut row = format!("  {nf:>2} {goods:>5} {d0:>3}  {total:>5}");
                for (defenders, lag) in [(Defenders::All, 0), (Defenders::All, 1), (Defenders::Victim, 0)] {
                    let (dom, stop) = shares(nf, goods, d0, defenders, lag, h);
                    row += &format!(" | {dom:7.2}% {stop:7.2}%");
                }
                out += &row;
                out += "\n";
            }
        }
    }
    out += "\na taking moves the margin by two: the D gains what its victim loses. Answered at once by all, the D is\n";
    out += "stopped in every scenario in which it acts iff it starts at most two below the coalition (D <= total - 2):\n";
    out += "after one taking it is still no stronger than all of them. Each round of delay allows another taking, two\n";
    out += "more of margin. Answered by the victim only, a D stronger than one unit (D >= 2 + goods) picks them off\n";
    out += "one by one. So W4 and W5 are one condition: the defenders together outweigh the D by more than what it\n";
    out += "can take before they answer. Anyone may defend (#36), and the record's speed is part of defence\n";
    out
}
