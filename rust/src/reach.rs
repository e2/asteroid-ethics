//! How far dependence reaches (`ae justify reach`): the exhaustive counterpart of Lean's `AE.Reach`.
//!
//! Four resources. A dialogue uses its direct means (a nonempty set of them). Each resource may need others:
//! a use of `u` needs one of a set of alternatives (its substitutes), or nothing. An *act* is a set of uses
//! that contains the direct means and, for each use in it, one of the alternatives it needs. A rule (the set
//! of resources it permits) passes for the dialogue if it permits every use of some act: the dialogue can go
//! on within the rule. A resource is *necessary* if every act uses it.
//!
//! Checked over every need structure, every set of direct means and every rule (4,096 × 15 × 16):
//! - **chain:** a rule forbidding a necessary resource never passes;
//! - **silence:** forbidding one resource that isn't necessary, and permitting the rest, always passes;
//! - **Reach:** where every need has a single alternative (no substitutes), the necessary resources are
//!   exactly the closure of the direct means under needs, Lean's `Reach`;
//! - **substitutes:** where a resource is needed only as one of several alternatives, it is not necessary on
//!   that account, so forbidding it alone passes (`substitute_not_protected`).
//!
//! Chain and silence follow from the definitions of act and necessary; they are run as a check of the code.
//! The content is the other two: the semantics (acts that can go on within a rule) is independent of Lean's
//! inductive closure, so their agreement without substitutes checks that `Reach` captures it, and the
//! substitutes count shows how much the closure would overclaim if alternatives were read as joint needs.

use std::fmt::Write;

const N: usize = 4;
const ALL: u8 = (1 << N) - 1;

/// For each resource, the set of alternatives a use of it needs (0: it needs nothing).
type Needs = [u8; N];

fn is_act(needs: &Needs, direct: u8, act: u8) -> bool {
    act & direct == direct && (0..N).all(|u| act & (1 << u) == 0 || needs[u] == 0 || act & needs[u] != 0)
}

fn acts(needs: &Needs, direct: u8) -> impl Iterator<Item = u8> + '_ {
    (0..=ALL).filter(move |&a| is_act(needs, direct, a))
}

fn passes(needs: &Needs, direct: u8, allowed: u8) -> bool {
    acts(needs, direct).any(|a| a & !allowed == 0)
}

fn necessary(needs: &Needs, direct: u8) -> u8 {
    acts(needs, direct).fold(ALL, |m, a| m & a)
}

/// Lean's `Reach` where every need is a single resource: the closure of `direct` under needs.
fn closure(needs: &Needs, direct: u8) -> u8 {
    let mut r = direct;
    loop {
        let next = (0..N).filter(|&u| r & (1 << u) != 0).fold(r, |m, u| m | needs[u]);
        if next == r {
            return r;
        }
        r = next;
    }
}

fn single(needs: &Needs) -> bool {
    needs.iter().all(|&s| s.count_ones() <= 1)
}

fn name(set: u8) -> String {
    let s: String = (0..N).filter(|&u| set & (1 << u) != 0).map(|u| (b'a' + u as u8) as char).collect();
    if s.is_empty() { "-".into() } else { s }
}

/// `ae justify reach`
pub fn report() -> String {
    let mut out = String::from("how far dependence reaches: four resources a-d; a use may need one of a set of alternatives\n");
    out += "an act is a set of uses with the direct means and, for each use, one alternative it needs; a rule passes\n";
    out += "if some act stays within it; a resource is necessary if every act uses it\n\n";
    let (mut worlds, mut cases, mut chain_bad, mut silence_bad, mut reach_bad) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let (mut single_worlds, mut subst_cases, mut subst_unprotected) = (0u64, 0u64, 0u64);
    let mut witness: Option<String> = None;
    let mut needs: Needs = [0; N];
    for code in 0..(1u32 << (3 * N)) {
        // each resource needs a subset of the other three
        for u in 0..N {
            let bits = ((code >> (3 * u)) & 7) as u8;
            let others: Vec<usize> = (0..N).filter(|&v| v != u).collect();
            needs[u] = (0..3).filter(|&i| bits & (1 << i) != 0).fold(0, |m, i| m | (1 << others[i]));
        }
        worlds += 1;
        let one = single(&needs);
        single_worlds += one as u64;
        for direct in 1..=ALL {
            let nec = necessary(&needs, direct);
            for allowed in 0..=ALL {
                cases += 1;
                if allowed & nec != nec && passes(&needs, direct, allowed) {
                    chain_bad += 1;
                }
            }
            for g in 0..N {
                let bit = 1u8 << g;
                if nec & bit == 0 && !passes(&needs, direct, ALL & !bit) {
                    silence_bad += 1;
                }
            }
            if one && nec != closure(&needs, direct) {
                reach_bad += 1;
            }
            // a resource some used resource needs only as one of several alternatives
            for u in 0..N {
                if direct & (1 << u) != 0 && needs[u].count_ones() >= 2 {
                    for g in 0..N {
                        let bit = 1u8 << g;
                        if needs[u] & bit != 0 && direct & bit == 0 {
                            subst_cases += 1;
                            if nec & bit == 0 && passes(&needs, direct, ALL & !bit) {
                                subst_unprotected += 1;
                                if witness.is_none() {
                                    let ns: Vec<String> = (0..N).map(|v| format!("{}:{}", name(1 << v), name(needs[v]))).collect();
                                    witness = Some(format!("needs [{}], direct {}: forbidding {} alone passes", ns.join(" "), name(direct), name(bit)));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    writeln!(out, "{worlds} need structures, {cases} (structure, direct means, rule) cases").unwrap();
    writeln!(out, "  chain: a rule forbidding a necessary resource passes in {chain_bad} cases").unwrap();
    writeln!(out, "  silence: forbidding one unnecessary resource alone fails in {silence_bad} cases").unwrap();
    writeln!(out, "  Reach: in the {single_worlds} structures without substitutes, necessary differs from Lean's closure in {reach_bad} cases").unwrap();
    writeln!(out, "  substitutes: of {subst_cases} resources needed by a direct means as one of several alternatives, {subst_unprotected} are unprotected alone; the rest are necessary through another need").unwrap();
    if let Some(w) = witness {
        writeln!(out, "    e.g. {w}").unwrap();
    }
    out += "\ndependence protects exactly the resources every act uses: a chain of needs without substitutes reaches\n";
    out += "them (Lean `chain_refutes`), and a resource outside every chain, or one of several substitutes, leaves the\n";
    out += "test silent (`unreached_silent`, `substitute_not_protected`). Far goods need R10 or R11 (#4)\n";
    out
}
