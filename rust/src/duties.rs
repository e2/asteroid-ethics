//! Directed duties over time (`ae justify duties`): the exhaustive counterpart of Lean's `AE.Form`, section
//! Directed (`crowding_out_refuted`, `compatible_duty_passes`, `duty_by_slot`).
//!
//! A bearer's body over four time slots. In each slot it may argue or perform a duty, not both. Its dialogue
//! uses a set of slots for arguing (its means); a duty owed to a claimant asks for performance. A rule is any
//! set of permitted (slot, activity) pairs (2^8 rules). It is:
//! - **consistent** if it never permits both activities in one slot;
//! - **honouring** a duty if it permits performing it ("ought implies may");
//! - **passing** the test if it permits every arguing slot of the dialogue.
//!
//! Two kinds of duty: **fixed**, performed in every slot of a set (service at those times), and **flexible**,
//! performed in any one slot of a set (a rescue that can be done at one of several moments). Checked over every
//! set of arguing slots, every duty and every rule: a consistent, honouring rule that passes exists exactly when
//! the duty can be performed outside the arguing slots, that is, for a fixed duty when its slots miss them, and
//! for a flexible one when some slot does. No enforcement enters: what refutes a duty is that performing it
//! crowds out arguing, and a duty that leaves room is not refuted.

use std::fmt::Write;

const S: usize = 4;
const SLOTS: u8 = (1 << S) - 1;

/// A rule: the slots where it permits arguing, and those where it permits the duty.
#[derive(Clone, Copy)]
struct Rule {
    argue: u8,
    duty: u8,
}

fn rules() -> impl Iterator<Item = Rule> {
    (0..=SLOTS).flat_map(|argue| (0..=SLOTS).map(move |duty| Rule { argue, duty }))
}

fn consistent(r: Rule) -> bool {
    r.argue & r.duty == 0
}

fn passes(r: Rule, arguing: u8) -> bool {
    r.argue & arguing == arguing
}

/// Fixed: every slot of `d`. Flexible: some slot of `d` (an empty set asks nothing).
fn honours(r: Rule, d: u8, flexible: bool) -> bool {
    if flexible { d == 0 || r.duty & d != 0 } else { r.duty & d == d }
}

fn name(set: u8) -> String {
    let s: String = (0..S).filter(|&i| set & (1 << i) != 0).map(|i| char::from(b'0' + i as u8)).collect();
    if s.is_empty() { "-".into() } else { s }
}

/// `ae justify duties`
pub fn report() -> String {
    let mut out = String::from("directed duties: a bearer's body over 4 slots; in each it may argue or perform a duty, not both\n");
    out += "a rule is consistent if it never permits both in one slot, honours a duty if it permits performing it,\n";
    out += "and passes if it permits every slot the bearer argues in\n\n";
    for (flexible, label) in [(false, "fixed duty (performed in every slot of its set)"), (true, "flexible duty (performed in any one slot of its set)")] {
        let (mut cases, mut agree, mut refuted, mut passing) = (0u32, 0u32, 0u32, 0u32);
        let mut witness = (None, None);
        for arguing in 1..=SLOTS {
            for d in 1..=SLOTS {
                cases += 1;
                let some = rules().any(|r| consistent(r) && honours(r, d, flexible) && passes(r, arguing));
                let room = if flexible { d & !arguing != 0 } else { d & arguing == 0 };
                agree += (some == room) as u32;
                if some {
                    passing += 1;
                    witness.0.get_or_insert(format!("arguing in {}, duty in {}", name(arguing), name(d)));
                } else {
                    refuted += 1;
                    witness.1.get_or_insert(format!("arguing in {}, duty in {}", name(arguing), name(d)));
                }
            }
        }
        writeln!(out, "{label}: {cases} cases (arguing slots × duty slots), {} rules each", 1 << (2 * S)).unwrap();
        writeln!(out, "  some consistent, honouring rule passes in {passing}, none in {refuted}").unwrap();
        writeln!(out, "  \"it passes exactly when the duty can be done outside the arguing slots\" holds in {agree} of {cases}").unwrap();
        if let (Some(p), Some(r)) = witness {
            writeln!(out, "  e.g. passes: {p}; refuted: {r}").unwrap();
        }
    }
    out += "\na duty, unenforced, is refuted exactly when performing it crowds out arguing (Lean `crowding_out_refuted`):\n";
    out += "a fixed duty when one of its slots is an arguing slot, a flexible one only when all of them are. Otherwise\n";
    out += "the rule that permits arguing where the bearer argues and the duty elsewhere passes (`compatible_duty_passes`):\n";
    out += "the duty is neither refuted nor required by the test\n";
    out
}
