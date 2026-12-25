//! `ae colony`: robot, drone or good (../docs/premises.md #188), and what the ledger says when a unit passes from
//! one to another while it has a part in something: it owes, holds, guards, is held.
//!
//! The table is the point of the exercise. Each pair of a passage and a role either cites the rows that settle it,
//! or is `None`: no row was found, and the simulator logs the case for review. `None` says that this table has no
//! answer, not that the model can't give one.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Robot,
    Drone,
    Good,
}

impl Kind {
    pub fn name(self) -> &'static str {
        ["robot", "drone", "good"][self as usize]
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Passage {
    pub from: Kind,
    pub to: Kind,
}

/// The part a unit has in something when it changes kind.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Role {
    Debtor,
    /// it attacked a life, and that isn't seen to be over
    Attacker,
    Victim,
    Guardian,
    Ward,
    Holder,
    Held,
    Gagger,
    Gagged,
    Owner,
    Member,
    Guard,
    Client,
    /// a good somebody owns
    Owned,
    /// a good somebody made by killing
    Killed,
    /// something is held for it
    Trust,
}
use Role::*;

pub const ROLES: [Role; 16] = [Debtor, Attacker, Victim, Guardian, Ward, Holder, Held, Gagger, Gagged, Owner, Member, Guard, Client, Owned, Killed, Trust];

impl Role {
    pub fn name(self) -> &'static str {
        [
            "a debtor", "an attacker", "a claimant", "a guardian", "a ward", "a holder", "one held", "a silencer", "one silenced", "an owner of places", "a member", "a hired guard", "a guard's client",
            "an owned body", "one killed", "one with a trust",
        ][self as usize]
    }
}

/// What the ledger says of a unit in role `r` that passes from one kind to another, and where.
pub fn crossing(p: Passage, r: Role) -> Option<(&'static str, &'static str)> {
    use Kind::*;
    match (p.from, p.to) {
        (Robot, Drone) => match r {
            Victim => Some(("its claim stays open, and what comes of it is held for it", "#148 #189")),
            Holder => Some(("a drone can't tell when to stop, so its hold ends; whoever else saw the attack may hold", "#36 #169 #188")),
            Held => Some(("a drone may be held on a doubt, and never killed", "#163 #188")),
            Gagger => Some(("the gag has to go, and anyone may take it off", "#36")),
            Gagged => Some(("the gag didn't make it a drone, losing the faculty did; whoever silenced it owes it a hearing still", "#188 #208")),
            Owner => Some(("what it had is its own, in trust until it argues again", "#148")),
            Guard => Some(("one that couldn't come has neglected nothing", "#158")),
            // it was a robot when it did the wrong: do its goods still answer, and who hands them over?
            Debtor => None,
            // is an attack begun by a robot its guardian's to answer for, once it has one?
            Attacker => None,
            // #189 speaks of a guardian that died; one that may recover is another case
            Guardian => None,
            Member | Client => None,
            Ward | Owned | Killed | Trust => None,
        },
        (Robot, Good) => match r {
            Debtor => Some(("its goods meet the claims in turn; what they don't cover lies where it falls", "#136 #155")),
            Attacker | Held => Some(("others can tell that it won't attack again: nothing is left to hold", "#134")),
            Victim => Some(("its claims are part of what it leaves", "#137")),
            Guardian => Some(("its drones have no guardian, and nobody broke a duty: whoever will may take them in", "#189")),
            Holder => Some(("whoever else saw the attack may hold", "#36 #169")),
            Gagger => Some(("the gag has to go, and anyone may take it off", "#36")),
            Gagged => Some(("it was never heard: whoever silenced it is judged by whatever it might have said", "#170 #208")),
            Owner => Some(("to its heir, or open to all but whoever ended it", "#137 #148")),
            Member => Some(("its deposit is part of what it leaves", "#137 #158")),
            Guard => Some(("one that couldn't come has neglected nothing", "#158")),
            // does the guard still owe its turns, and to the heir?
            Client => None,
            Ward | Owned | Killed | Trust => None,
        },
        (Drone, Robot) => match r {
            Debtor => Some(("what it did as a drone falls on its guardian; what it owed before is still its own", "#188")),
            Victim => Some(("its claims are its own to make now", "#148 #188")),
            Ward => Some(("custody ends", "#145 #188")),
            Held => Some(("a doubt was enough to hold a drone and isn't for a robot", "#185 #188")),
            Trust => Some(("what was held for it is its own", "#148 #189")),
            Owner => Some(("what was held for it is its own", "#148")),
            Gagged => Some(("it is a robot silenced, and is owed a hearing", "#208")),
            // it struck as a drone, and nobody can tell whether as a robot it would go on
            Attacker => None,
            _ => None,
        },
        (Drone, Good) => match r {
            Ward => Some(("whether its guardian broke its duty is judged by what it did", "#187 #188")),
            Held => Some(("whoever held it had to keep it alive", "#157 #163")),
            Debtor => Some(("its goods meet the claims in turn", "#136")),
            Owner => Some(("to the heir it named as a robot, or open to all but whoever ended it", "#137 #148 #188")),
            Attacker => Some(("others can tell that it won't attack again", "#134")),
            // #189 says whose the trust is when the drone comes to argue, and not when it never will
            Trust => None,
            // and who makes the claims of one that never had a word?
            Victim => None,
            _ => None,
        },
        (Good, Drone) => match r {
            Owned => Some(("waking ends every other's right to the body: what its owner has is custody", "#145 #148")),
            // the harm done to it has turned out not to be for good: what of whoever is held for it?
            Killed => None,
            _ => None,
        },
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    /// Every row and section cited anywhere in the colony exists in the ledger or the kernel's document.
    #[test]
    fn citations_exist() {
        let read = |p: &str| std::fs::read_to_string(format!("{}/{p}", env!("CARGO_MANIFEST_DIR"))).unwrap();
        let (ledger, kernel) = (read("../docs/premises.md"), read("../docs/kernel.md"));
        let mut n = 0;
        for f in ["src/colony.rs", "src/colony_law.rs", "src/colony_mind.rs", "src/colony_play.rs"] {
            let text = read(f);
            for part in text.split('#').skip(1) {
                let id: String = part.chars().take_while(|c| c.is_ascii_digit()).collect();
                if !id.is_empty() {
                    assert!(ledger.contains(&format!("\n| {id} | ")), "{f} cites #{id}, which isn't in the ledger");
                    n += 1;
                }
            }
            for part in text.split("kernel.md §").skip(1) {
                let id: String = part.chars().take_while(|c| c.is_ascii_digit() || *c == '.').collect();
                assert!(id.is_empty() || kernel.contains(&format!("# {} ", id.trim_end_matches('.'))), "{f} cites kernel.md §{id}");
            }
        }
        assert!(n > 100, "only {n} citations found");
    }
}
