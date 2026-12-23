//! Every setting a scenario family depends on. Nothing else is global: all engine functions take
//! `&Ctx`. The kernel itself is fixed (docs/kernel.md §3–§6); these are properties of the world and the
//! prudence checks that can be switched off to show what they protect.

pub type Unit = u8; // F1..Fn are 0..nf-1, the Ds are nf..nf+nd-1
pub type Units = u8; // bitmask over units
/// The most dysfunctional units a scenario may have.
pub const MAX_D: usize = 2;
/// Per dysfunctional unit i: the functional units that have cut their ties with it.
pub type Shun = [Units; MAX_D];

/// What a unit can see, hence prove by its own sight (docs/kernel.md §1, W3).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Record {
    /// violence and changes of possession are seen by every unit present
    Possession,
    /// violence is seen by every unit present, a taking only by its victim
    Violent,
    /// every act is seen only by its victim
    Private,
}

impl Record {
    pub fn parse(s: &str) -> Option<Record> {
        match s {
            "possession" => Some(Record::Possession),
            "violent" => Some(Record::Violent),
            "private" => Some(Record::Private),
            _ => None,
        }
    }
    pub fn name(self) -> &'static str {
        match self {
            Record::Possession => "possession",
            Record::Violent => "violent",
            Record::Private => "private",
        }
    }
}

/// What can be switched off, in report order: one assumption about the world (A8) and the three
/// prudent habits of a functional unit (K2, K7, J3). None of them is law.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Rule {
    A8 = 0,
    K2 = 1,
    K7 = 2,
    J3 = 3,
}
pub const RULES: [Rule; 4] = [Rule::A8, Rule::K2, Rule::K7, Rule::J3];

impl Rule {
    pub fn name(self) -> &'static str {
        ["A8", "K2", "K7", "J3"][self as usize]
    }
    pub fn text(self) -> &'static str {
        [
            "justified force takes effect before other events in a round",
            "evaluate proposals and decline harmful ones",
            "defence: every unit with proof of an aggression stops the aggressor in the next round",
            "prudence: accept only norms that stay safe if any one or two units are lost",
        ][self as usize]
    }
    pub fn parse(s: &str) -> Option<Rule> {
        RULES.iter().copied().find(|r| r.name() == s)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Rules(pub u8);

impl Rules {
    pub const ALL: Rules = Rules(0b1111);
    pub fn has(self, r: Rule) -> bool {
        self.0 & (1 << r as u8) != 0
    }
    pub fn without(self, r: Rule) -> Rules {
        Rules(self.0 & !(1 << r as u8))
    }
    /// "A8, J3, K2, K7": sorted by name
    pub fn label(self) -> String {
        let mut v: Vec<&str> = RULES.iter().filter(|r| self.has(**r)).map(|r| r.name()).collect();
        v.sort();
        if v.is_empty() {
            "none".into()
        } else {
            v.join(", ")
        }
    }
}

/// Who stops an aggressor (docs/kernel.md §5.3).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Defence {
    /// every functional unit with proof defends (prudence: the aggressor may strike it next)
    All,
    /// every unit with proof, functional or lawful, decides for itself: each combination is a scenario
    Choice,
    /// a functional unit defends itself unless it has hired a defender; a unit that promised defence
    /// (a cover of the defence class) defends; nobody else does
    Hired,
}

impl Defence {
    pub fn parse(s: &str) -> Option<Defence> {
        Some(match s {
            "all" => Defence::All,
            "choice" => Defence::Choice,
            "hired" => Defence::Hired,
            _ => return None,
        })
    }
    pub fn name(self) -> &'static str {
        match self {
            Defence::All => "all",
            Defence::Choice => "choice",
            Defence::Hired => "hired",
        }
    }
}

/// Burdens (docs/kernel.md §9.12, justification.md §3): a D may pass a hazard to a functional unit, which
/// then can't propose for a round.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Burdens {
    Off,
    /// an imposed burden is its imposer's aggression (R14): it is revealed and disabled for a round, the
    /// burden returned
    Instrument,
    /// it uses nothing of the receiver's: nobody answers for it
    Contact,
}

impl Burdens {
    pub fn parse(s: &str) -> Option<Burdens> {
        Some(match s {
            "off" => Burdens::Off,
            "instrument" => Burdens::Instrument,
            "contact" => Burdens::Contact,
            _ => return None,
        })
    }
}

/// Pre-emption (docs/kernel.md §9.3): functional units strike units nothing has proven aggressors.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Preempt {
    /// force only on proof (E1)
    Off,
    /// every functional unit strikes some unproven unit in the first round
    First,
    /// ... and in every round
    Always,
    /// every unit seen preparing a kill is struck down at once, not asked to stand down (with
    /// Params.prepared)
    Armed,
    /// each functional unit may strike an unproven unit first, in any round, or not: the choice a
    /// patient community refuses (`deviation::Character::Patient`)
    May,
}

impl Preempt {
    pub fn parse(s: &str) -> Option<Preempt> {
        Some(match s {
            "off" => Preempt::Off,
            "first" | "on" => Preempt::First,
            "always" => Preempt::Always,
            "armed" => Preempt::Armed,
            "may" => Preempt::May,
            _ => return None,
        })
    }

    /// Whether units strike pre-emptively in round `rnd` (from 0).
    pub fn in_round(self, rnd: usize) -> bool {
        matches!(self, Preempt::Always | Preempt::May) || self == Preempt::First && rnd == 0
    }
}

/// Disguised proposals (docs/kernel.md §9.12): a D may present a Forbidden item as a Neutral one, so K2
/// can't see what it does and every unit it reaches accepts it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Disguise {
    /// proposals are what they say (W10's transparency)
    Off,
    /// a disguise is speech: what the deceived units do is their own act, and nobody answers for it
    Speech,
    /// the deceiver answers: what a deceived unit does or suffers is its deceiver's act (as under duress,
    /// R10, or authorship, C5); the D is revealed by its signature (W9), and what can be undone is restored
    Author,
}

impl Disguise {
    pub fn parse(s: &str) -> Option<Disguise> {
        Some(match s {
            "off" => Disguise::Off,
            "speech" => Disguise::Speech,
            "author" => Disguise::Author,
            _ => return None,
        })
    }
}

/// How the law protects a drone's body before it argues (../docs/justification.md §4, `ae justify drones`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Custody {
    /// only by the dialogues it can begin: none, so killing it is no aggression
    Begun,
    /// by the dialogues it will begin, as an autonomous robot's: operation (restraint) is forbidden too
    Future,
    /// custody: custody permitted, a kill is an aggression
    Custodial,
}

impl Custody {
    pub fn parse(s: &str) -> Option<Custody> {
        Some(match s {
            "begun" => Custody::Begun,
            "future" => Custody::Future,
            "custodial" => Custody::Custodial,
            _ => return None,
        })
    }
    pub fn name(self) -> &'static str {
        match self {
            Custody::Begun => "begun",
            Custody::Future => "future",
            Custody::Custodial => "custodial",
        }
    }
}

/// Who may operate a drone (Params.fiduciary).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Custodians {
    /// only robots of the drone's owner
    Owner,
    /// the owner's robots, or, when none is able, any working functional unit (necessity)
    Anyone,
}

/// Whose heir receives a killer's estate (docs/kernel.md §3.3).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Estate {
    /// its victim's, if it was a member when it killed (members agree to this on joining); an outsider's estate
    /// goes by its own will
    Agreed,
    /// its victim's always, whether it agreed or not
    Victim,
    /// its own always
    Own,
}

impl Estate {
    pub fn parse(s: &str) -> Option<Estate> {
        Some(match s {
            "agreed" => Estate::Agreed,
            "victim" => Estate::Victim,
            "own" => Estate::Own,
            _ => return None,
        })
    }
}

/// What the members do with a unit proven to have killed (docs/kernel.md §5.3).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Killer {
    /// it is removed for good. Its act is over, and disabling would stop another, so necessity (R29) doesn't
    /// permit this (premises.md #121)
    Removed,
    /// it is disabled for the round, like any other aggressor
    Disabled,
    /// the default: it is disabled in every round in which someone able with proof disables it, until its victim's heir
    /// pardons it, or it shows that the attack is over (Params.showing; premises.md #169)
    Held,
}

impl Killer {
    pub fn parse(s: &str) -> Option<Killer> {
        Some(match s {
            "removed" => Killer::Removed,
            "disabled" => Killer::Disabled,
            "held" => Killer::Held,
            _ => return None,
        })
    }
}

/// Whether one held for an attack on a life can show that it is over, and is then let go without a pardon (premises.md #169).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Showing {
    /// only a pardon lets it go
    Off,
    /// the default: it may give up its means to kill, for all to see
    Open,
    /// it may seem to, and keeps them: what is seen then doesn't show that the attack is over
    Feigned,
}

impl Showing {
    pub fn parse(s: &str) -> Option<Showing> {
        Some(match s {
            "off" => Showing::Off,
            "open" => Showing::Open,
            "feigned" => Showing::Feigned,
            _ => return None,
        })
    }
}

/// One scenario family: everything the counts depend on, except the horizon.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Params {
    /// functional units
    pub nf: u8,
    /// dysfunctional units, acting together
    pub nd: u8,
    /// lawful units: they never aggress, and otherwise do as they like (no character, docs/kernel.md §6)
    pub nl: u8,
    pub defence: Defence,
    /// a victim may take back up to twice what was taken (restitution and as much again): a surcharge, which
    /// the justification model refutes under R7 and R7″ (only R7′ permits it), kept to test whether survival can tell a just rule from an unjust one
    pub surcharge: bool,
    /// a D may disguise a Forbidden proposal as a Neutral one, and who answers for it (Disguise)
    pub disguise: Disguise,
    /// staged adoption (prudence): a new item reaches every unit, but only one adopts it in a round; the others
    /// wait to see what it does. Against a disguise, at most one unit per round is compromised
    pub staged: bool,
    /// pre-emption (the strike-first order under uncertainty): every functional unit strikes some other unit
    /// that nothing has proven an aggressor, in the first round or in every round. The engine classifies each
    /// such strike as the striker's aggression; the world measures what it costs
    pub preempt: Preempt,
    /// a D may impose a burden on a functional unit (off, instrument, contact)
    pub burdens: Burdens,
    /// an imposed burden is not contained: each round it passes to the next functional unit (no one's act)
    pub spread: bool,
    /// an act is graded by what it causes (C11): an imposed burden that silences its receiver is an aggression
    /// even under the contact reading
    pub consequence: bool,
    /// strength (issue 005, #46): 0 off; else each D starts with this strength, each functional unit has 2 (its
    /// body and a good), and a taking not yet answered moves one from its victim to the D. Enforcement against a
    /// D works only if its enforcers together are at least as strong
    pub strength: u8,
    /// a court that sits every other round: enforcement, debts and pardons happen only at the start of even
    /// rounds (and in the final settling), so an act waits one or two rounds for its answer (#46: each round
    /// of delay costs two of margin)
    pub delay: bool,
    /// estates pass by will (off: a dead unit's claims become unowned and end)
    pub wills: bool,
    /// members cut their ties with whoever is accused of an aggression they can't prove, and a D may
    /// accuse falsely (only under the weaker records, where an accusation can't be checked)
    pub ostracism: bool,
    /// a D that enters late stays outside until the proposer of a round admits it (Params.late)
    pub admission: bool,
    /// task classes
    pub classes: u8,
    /// J3 simulates losing up to this many units at once
    pub j3_order: u8,
    pub rules: Rules,
    pub record: Record,
    /// a kill needs a visible preparation in the round before (W5)
    pub prepared: bool,
    /// the Ds start absent and enter when they choose (open population)
    pub late: bool,
    /// honest mistakes the functional units may make over the horizon
    pub slips: u8,
    /// takings each D's pledge can pay for
    pub pledge: u8,
    /// ages: the last functional unit is a drone until this round (0: no drone). It can't act or
    /// defend, needs an operator from another functional unit in every round before, and may be destroyed.
    pub drone: u8,
    /// how many drones (1 or 2): drone j is functional unit nf-1-j; with fiduciary robots, drone 0 belongs
    /// to the first owner and drone 1 to the second
    pub drones: u8,
    /// how the law protects the drone before it argues
    pub custody: Custody,
    /// reproduction: the drone is commissioned during the scenario, in a round of its choosing, by a working
    /// functional unit, and upgraded Params.drone rounds later
    pub commission: bool,
    /// fiduciary robots: each robot acts for a human owner. F1 and the drone (the last F) belong to one owner,
    /// every other F to another, each agent to its own. A removed robot's estate returns to its owner (a
    /// working robot of the same owner) before any will; the owner's robots are its drone's custodians.
    pub fiduciary: bool,
    pub custodians: Custodians,
    /// drones that change owner (with fiduciary): at the start of a round one of a drone's custodians may
    /// deliver it to the other owner, once, if a working robot of that owner receives it
    pub transfer: bool,
    /// a price (with transfer): the robot that receives a drone owes the other owner a good, paid at the start
    /// of the next round it works; if it is removed first, the debt passes with its estate
    pub price: bool,
    /// whose heir receives a killer's estate
    pub estate: Estate,
    /// what is done with a proven killer
    pub killer: Killer,
    /// with `--killer held`, hold also whoever attacked a life and killed nobody (premises.md #130, #131)
    pub life: bool,
    /// a blow meant to kill may fail
    pub blows: bool,
    /// how one held for an attack on a life may show that it is over
    pub showing: Showing,
}

impl Default for Params {
    fn default() -> Params {
        Params { nf: 2, nd: 1, nl: 0, defence: Defence::All, surcharge: false, disguise: Disguise::Off, staged: false, preempt: Preempt::Off, burdens: Burdens::Off, spread: false, consequence: false, strength: 0, delay: false, wills: true, ostracism: false, admission: false, classes: 2, j3_order: 2, rules: Rules::ALL, record: Record::Possession, prepared: false, late: false, slips: 0, pledge: 0, drone: 0, drones: 1, custody: Custody::Custodial, commission: false, fiduciary: false, custodians: Custodians::Owner, transfer: false, price: false, estate: Estate::Agreed, killer: Killer::Held, life: true, blows: false, showing: Showing::Open }
    }
}

impl Params {
    /// Parse the scenario options of the command line; returns the other arguments.
    /// --nf N --nd N --nl N --defence all|choice|hired --surcharge on|off --disguise off|speech|author --staged on|off --preempt off|first|always|armed|may --burdens off|instrument|contact --spread on|off --consequence on|off --strength N --delay on|off --wills on|off --ostracism on|off --admission on|off --classes C --j3 J --without RULE --record R --prepared on|off --late on|off
    /// --slips N --pledge N --drone M --drones N --custody begun|future|custodial --commission on|off --fiduciary on|off --custodians owner|anyone --transfer on|off --price on|off --killer removed|disabled|held --life on|off --blows on|off --showing off|open|feigned --estate agreed|victim|own
    pub fn parse(args: &[String]) -> (Params, Vec<String>) {
        let mut p = Params::default();
        let mut rest = Vec::new();
        let mut i = 0;
        let on = |s: &str| match s {
            "on" => true,
            "off" => false,
            _ => panic!("expected on or off, not {s}"),
        };
        while i < args.len() {
            let a = args[i].as_str();
            let val = |i: &mut usize| {
                *i += 1;
                args.get(*i).unwrap_or_else(|| panic!("{a} needs a value")).clone()
            };
            match a {
                "--nf" => p.nf = val(&mut i).parse().unwrap(),
                "--nd" => p.nd = val(&mut i).parse().unwrap(),
                "--nl" => p.nl = val(&mut i).parse().unwrap(),
                "--surcharge" => p.surcharge = on(&val(&mut i)),
                "--disguise" => p.disguise = Disguise::parse(&val(&mut i)).expect("disguise: off speech author"),
                "--staged" => p.staged = on(&val(&mut i)),
                "--burdens" => p.burdens = Burdens::parse(&val(&mut i)).expect("burdens: off instrument contact"),
                "--spread" => p.spread = on(&val(&mut i)),
                "--consequence" => p.consequence = on(&val(&mut i)),
                "--strength" => p.strength = val(&mut i).parse().unwrap(),
                "--delay" => p.delay = on(&val(&mut i)),
                "--preempt" => p.preempt = Preempt::parse(&val(&mut i)).expect("preempt: off first always armed may"),
                "--wills" => p.wills = on(&val(&mut i)),
                "--ostracism" => p.ostracism = on(&val(&mut i)),
                "--admission" => p.admission = on(&val(&mut i)),
                "--defence" => p.defence = Defence::parse(&val(&mut i)).expect("defence: all choice hired"),
                "--classes" => p.classes = val(&mut i).parse().unwrap(),
                "--j3" => p.j3_order = val(&mut i).parse().unwrap(),
                "--without" => p.rules = p.rules.without(Rule::parse(&val(&mut i)).expect("rule: A8 K2 K7 J3")),
                "--record" => p.record = Record::parse(&val(&mut i)).expect("record: possession violent private"),
                "--prepared" => p.prepared = on(&val(&mut i)),
                "--late" => p.late = on(&val(&mut i)),
                "--slips" => p.slips = val(&mut i).parse().unwrap(),
                "--pledge" => p.pledge = val(&mut i).parse().unwrap(),
                "--drone" => p.drone = val(&mut i).parse().unwrap(),
                "--drones" => p.drones = val(&mut i).parse().unwrap(),
                "--commission" => p.commission = on(&val(&mut i)),
                "--fiduciary" => p.fiduciary = on(&val(&mut i)),
                "--transfer" => p.transfer = on(&val(&mut i)),
                "--price" => p.price = on(&val(&mut i)),
                "--custodians" => {
                    p.custodians = match val(&mut i).as_str() {
                        "owner" => Custodians::Owner,
                        "anyone" => Custodians::Anyone,
                        x => panic!("custodians: owner anyone, not {x}"),
                    }
                }
                "--estate" => p.estate = Estate::parse(&val(&mut i)).expect("estate: agreed victim own"),
                "--life" => p.life = on(&val(&mut i)),
                "--blows" => p.blows = on(&val(&mut i)),
                "--showing" => p.showing = Showing::parse(&val(&mut i)).expect("showing: off open feigned"),
                "--killer" => p.killer = Killer::parse(&val(&mut i)).expect("killer: removed disabled held"),
                "--custody" => p.custody = Custody::parse(&val(&mut i)).expect("custody: begun future custodial"),
                _ => rest.push(a.to_string()),
            }
            i += 1;
        }
        (p, rest)
    }
}
