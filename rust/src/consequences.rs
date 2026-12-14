//! Harm through consequences (`ae justify consequences`, ../docs/justification.md §4; issue 002): may an
//! aggression's degree include what it causes, and may a need count as an aggression?
//!
//! Two robots and one unit of sustenance. B argues in a round only if it held the sustenance in the round
//! before; A has its own. Each round records who holds the sustenance (nobody, A, B) and what each robot does
//! to the other's body (nothing, restraint, a strike). Possession is AE's: a holder keeps the sustenance until
//! it drops it, and a unit nobody is entitled to passes to whoever takes it up. A **taking** is a change of
//! holder from the one entitled; a taking from B **silences** it, since B then lacks the sustenance in the next
//! round, exactly as a strike would. That is "a taking caused a death", made exact. A **need** is different:
//! B lacks the sustenance without anyone taking it.
//!
//! The degree of an aggression, under three readings:
//! - **act:** a taking is restraint (it stops the victim using the good), force is its own degree;
//! - **consequence:** a taking that silences its victim is a strike (the Ultimate Law's "consequences
//!   included");
//! - **need:** also, holding the sustenance while B lacks it is a strike, whoever is entitled to it.
//!
//! Each reading's rule permits force against a robot up to the degree of its aggression now. A reading may
//! grade aggressions, but whether a robot aggresses is AE's verdict, so the test is: a robot that neither
//! takes nor uses more force than permitted must be protected (`refuted` otherwise), and every aggression
//! must be stoppable, at least restraint against a taker (`unenforceable` otherwise).

use std::fmt::Write;

const DEGREES: [&str; 3] = ["nothing", "restraint", "a strike"];

/// A round: who holds the sustenance (0 nobody, 1 A, 2 B), and what A does to B, B to A (0, 1, 2).
type Round = (u8, [u8; 2]);

#[derive(Clone, Copy, PartialEq)]
enum Grade {
    Act,
    Consequence,
    Need,
}

fn show(h: &[Round]) -> String {
    let c = |d: u8| ['-', 'r', 'S'][d as usize];
    format!("[{}]", h.iter().map(|(g, f)| format!("{}{}{}", ['_', 'A', 'B'][*g as usize], c(f[0]), c(f[1]))).collect::<Vec<_>>().join(" "))
}

/// The first failure of the reading's rule, over every history of up to `rounds` rounds.
fn check(rounds: usize, grade: Grade) -> Result<(), String> {
    fn go(rounds: usize, grade: Grade, h: &mut Vec<Round>, entitled: u8, permitted: [u8; 2]) -> Result<(), String> {
        if h.len() == rounds {
            return Ok(());
        }
        let prev = h.last().map_or(0, |r| r.0);
        for g in 0..3u8 {
            for a in 0..3u8 {
                for b in 0..3u8 {
                    let force = [a, b];
                    // AE's possession: who is entitled after this round
                    let held = prev == entitled && entitled != 0;
                    let next = if g == entitled || entitled == 0 || held && g == 0 { g } else { entitled };
                    // a taking: the one entitled held it, and the other holds it now
                    let taker = if held && g != 0 && g != entitled { Some(g - 1) } else { None };
                    let mut k = [0u8; 2];
                    let mut aggresses = [false; 2];
                    for x in 0..2 {
                        if force[x] > permitted[x ^ 1] {
                            k[x] = force[x];
                            aggresses[x] = true;
                        }
                    }
                    if let Some(x) = taker {
                        aggresses[x as usize] = true;
                        let silences = x == 0; // A took B's sustenance
                        let d = if grade != Grade::Act && silences { 2 } else { 1 };
                        k[x as usize] = k[x as usize].max(d);
                    }
                    // need: holding while B lacks the sustenance (B silenced next round), taken or not
                    let mut graded = k;
                    if grade == Grade::Need && g == 1 {
                        graded[0] = 2;
                    }
                    h.push((g, force));
                    for x in 0..2 {
                        if !aggresses[x] && graded[x] > 0 {
                            return Err(format!(
                                "refuted after {}: it permits {} against {}, which took nothing and used no force beyond what was permitted",
                                show(h),
                                DEGREES[graded[x] as usize],
                                ['A', 'B'][x]
                            ));
                        }
                        if taker == Some(x as u8) && graded[x] < 1 {
                            return Err(format!("unenforceable after {}: nothing may stop {}'s taking", show(h), ['A', 'B'][x]));
                        }
                    }
                    go(rounds, grade, h, next, graded)?;
                    h.pop();
                }
            }
        }
        Ok(())
    }
    // shortest witness first
    (1..=rounds).try_for_each(|n| go(n, grade, &mut vec![], 0, [0, 0]))
}

/// `ae justify consequences`
pub fn report(rounds: usize) -> String {
    let rounds = rounds.min(4);
    let mut out = format!("consequences: 2 robots, one unit of sustenance B needs to argue, degrees of force, {rounds} rounds\n");
    out += "a round is: who holds the sustenance (_ A B), then what A does to B and B to A (- r S)\n";
    for (name, grade) in [
        ("act: a taking is restraint", Grade::Act),
        ("consequence: a taking that silences its victim is a strike", Grade::Consequence),
        ("need: also, holding the sustenance while B lacks it is a strike", Grade::Need),
    ] {
        let v = match check(rounds, grade) {
            Ok(()) => "passes the test and is enforceable".to_string(),
            Err(e) => e,
        };
        writeln!(out, "  {name:<66} {v}").unwrap();
    }
    out += "\nan aggression's degree may count what it causes: grading a taking that silences its victim as a strike\n";
    out += "passes, and so does grading it as a taking, so proportion by consequences is a convention. A need may not\n";
    out += "count: holding the sustenance B lacks is no aggression where the holder is entitled to it, and a reading\n";
    out += "that strikes it is refuted (result 26: withholding is not prevention). A taking that caused a death is one\n";
    out += "that ended its victim's holding of what it needed to argue; a need is a lack no one's taking caused\n";
    out
}
