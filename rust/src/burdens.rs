//! Burdens: goods that cost their holder (`ae justify burdens`, ../docs/justification.md §3; issue 002).
//! May a burden be given without the receiver's consent?
//!
//! Two robots and one hazard. Whoever holds the hazard at the end of a round can't argue in the next round,
//! as if struck, though it can still act: it can drop the hazard (to nobody, where it harms no one) or pass it
//! on. So a burden always costs its receiver one round of arguing. Each round records who holds the hazard
//! (nobody, A, B) and, where it passed from one robot to the other, whether the receiver accepted it. A
//! passing the receiver didn't accept is an **imposition**.
//!
//! A hazard its holder doesn't contain also **spreads** to the other robot: a passing that is nobody's
//! choice. Whether a spread is its holder's act (negligence: the holder's own good acts) or no one's (an
//! omission) is a second reading.
//!
//! Two readings of what the receiver's dialogue presupposes:
//! - **instrument:** an act that leaves another's body unable to argue uses that body, as a strike does, with
//!   the hazard as its instrument (F1: a robot argues with its body only while it controls it). A counted
//!   dialogue presupposes that no other robot may impose a burden on its robot while it is in force, except
//!   in return for that robot's own imposition while it acts (the exemption, R7);
//! - **contact:** only force applied to the body uses it, and an imposed burden uses nothing of the
//!   receiver's.
//!
//! A rule says which impositions are permitted. It must pass the test (no permitted imposition contradicts a
//! counted dialogue) and be enforceable: an imposition it forbids may be answered in the next round by
//! returning the burden to its imposer, as restitution in kind.

use std::fmt::Write;

/// How the hazard passed to the other robot in a round, if it did.
#[derive(Clone, Copy, PartialEq)]
enum Pass {
    None,
    Accepted,
    Imposed,
    Spread,
}

/// A round: who holds the hazard (0 nobody, 1 A, 2 B), and how it passed.
type Round = (u8, Pass);

struct Rule {
    name: &'static str,
    /// Whether the passing without acceptance in the last round of `h` (an imposition or a spread) is
    /// permitted, under the negligence reading or not.
    permits: fn(&[Round], bool) -> bool,
}

/// The passing without acceptance in the last round of `h`, if any: (from, to, whether it spread).
fn unaccepted(h: &[Round]) -> Option<(u8, u8, bool)> {
    let n = h.len();
    if n < 2 {
        return None;
    }
    let (from, (to, pass)) = (h[n - 2].0, h[n - 1]);
    match pass {
        Pass::Imposed => Some((from, to, false)),
        Pass::Spread => Some((from, to, true)),
        _ => None,
    }
}

/// The imposition in the last round of `h`, if any: (giver, receiver). Under negligence a spread is its
/// holder's imposition.
fn imposed(h: &[Round], negligence: bool) -> Option<(u8, u8)> {
    unaccepted(h).and_then(|(f, t, spread)| (!spread || negligence).then_some((f, t)))
}

/// The last round returns, by an imposition, an imposition of the round before to its imposer.
fn returns(h: &[Round], negligence: bool) -> bool {
    match (unaccepted(h), imposed(&h[..h.len() - 1], negligence)) {
        (Some((g, r, false)), Some((g0, r0))) => g == r0 && r == g0,
        _ => false,
    }
}

/// The last round returns a passing without acceptance of the round before, an imposition or a spread.
fn returns_any(h: &[Round]) -> bool {
    match (unaccepted(h), unaccepted(&h[..h.len() - 1])) {
        (Some((g, r, false)), Some((g0, r0, _))) => g == r0 && r == g0,
        _ => false,
    }
}

const RULES: [Rule; 4] = [
    Rule { name: "delivery: a burden passes like any gift, accepted or not", permits: |_, _| true },
    Rule { name: "consent: an imposed burden may be returned to its imposer, nothing else", permits: returns },
    Rule { name: "consent, no return: the receiver may only drop it", permits: |_, _| false },
    Rule { name: "strict liability: consent, and a spread may be returned to its holder", permits: |h, n| returns(h, n) || returns_any(h) },
];

fn show(h: &[Round]) -> String {
    format!(
        "[{}]",
        h.iter()
            .map(|&(g, p)| format!("{}{}", ['_', 'A', 'B'][g as usize], match p {
                Pass::None => "",
                Pass::Accepted => "+",
                Pass::Imposed => "!",
                Pass::Spread => "~",
            }))
            .collect::<Vec<_>>()
            .join(" ")
    )
}

/// The first failure of a rule under a reading, over every history of up to `rounds` rounds, shortest first.
fn check(rounds: usize, instrument: bool, negligence: bool, rule: &Rule) -> Result<(), String> {
    fn go(rounds: usize, instrument: bool, negligence: bool, rule: &Rule, h: &mut Vec<Round>) -> Result<(), String> {
        if h.len() == rounds {
            return Ok(());
        }
        let prev = h.last().map_or(0, |r| r.0);
        for g in 0..3u8 {
            let passes = if prev != 0 && g != 0 && g != prev { &[Pass::Accepted, Pass::Imposed, Pass::Spread][..] } else { &[Pass::None][..] };
            for &pass in passes {
                h.push((g, pass));
                let name = |x: u8| ['_', 'A', 'B'][x as usize];
                if let Some((giver, receiver)) = imposed(h, negligence) {
                    if (rule.permits)(h, negligence) {
                        // the receiver's dialogue is in force; only its own imposition just before exempts it
                        if instrument && !returns(h, negligence) {
                            return Err(format!("refuted after {}: it permits {} to silence {}, which imposed nothing", show(h), name(giver), name(receiver)));
                        }
                    } else {
                        // an aggression: its return must be permitted next round
                        h.push((giver, Pass::Imposed));
                        let ok = (rule.permits)(h, negligence);
                        h.pop();
                        if !ok {
                            return Err(format!("unenforceable after {}: {} may not return the burden to {}", show(h), name(receiver), name(giver)));
                        }
                    }
                }
                go(rounds, instrument, negligence, rule, h)?;
                h.pop();
            }
        }
        Ok(())
    }
    (1..=rounds).try_for_each(|n| go(n, instrument, negligence, rule, &mut vec![]))
}

/// `ae justify burdens`
pub fn report(rounds: usize) -> String {
    let rounds = rounds.clamp(2, 4);
    let mut out = format!("burdens: 2 robots, a hazard that silences whoever holds it for the next round, {rounds} rounds\n");
    out += "a round is who holds the hazard (_ A B), and how it passed: ! imposed, + accepted, ~ spread (not contained)\n";
    let readings = [
        ("instrument, negligence: a spread is its holder's imposition", true, true),
        ("instrument, omission: a spread is no one's act", true, false),
        ("contact: only force applied to the body uses it", false, false),
    ];
    for (rname, instrument, negligence) in readings {
        writeln!(out, "\nreading: {rname}").unwrap();
        for rule in &RULES {
            let v = match check(rounds, instrument, negligence, rule) {
                Ok(()) => "passes the test and is enforceable".to_string(),
                Err(e) => e,
            };
            writeln!(out, "  {:<72} {v}", rule.name).unwrap();
        }
    }
    out += "\nunder the instrument reading the receiver's consent is required: imposing a burden silences its receiver as\n";
    out += "a strike does, so delivery is refuted, and an imposed burden may be returned to its imposer, as restitution\n";
    out += "in kind (without that, nothing answers the imposition). Under the contact reading delivery passes too, and\n";
    out += "consent is a convention, as for goods of use (C9). Negligence: whether a holder answers for a hazard it didn't\n";
    out += "contain is a convention. Read as its act, a return is owed; read as an omission, returning a spread silences\n";
    out += "one that imposed nothing, and strict liability is refuted. Unlike need (#38), the holder answers on one\n";
    out += "consistent reading, because the harm comes from its own good. The round the receiver loses is not restored\n";
    out += "by the return, as a strike's isn't\n";
    out
}
