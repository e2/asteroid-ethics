//! Words that several tables use, each with all the values it has. A table that asks for one of these says so by its type, and a `match` over one has to answer for
//! every value: a new value is a question that the compiler puts to every table (../../docs/terms.md).
//!
//! Before there were these, the tables had numbers. 1 was "couldn't tell" in the table on neglect and "would have been told had it asked" in that on who pays, and how somebody had
//! come to be without its drone was found missing four times over, once in each place (#414, #419, #422, #427).

/// What one could tell of a harm to come (#290, #411, #412). In law: actual knowledge, constructive knowledge, none.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Knew { Saw, HadItAsked, CouldntTell }

impl Knew {
    pub(super) const ALL: [Knew; 3] = [Knew::Saw, Knew::HadItAsked, Knew::CouldntTell];
    pub(super) fn could_tell(self) -> bool {
        match self {
            Knew::Saw | Knew::HadItAsked => true,
            Knew::CouldntTell => false,
        }
    }
}

/// Whether one that stood by could have done anything (#361).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Could { TellAndAvert, NotTell, NotAvert }

impl Could {
    pub(super) const ALL: [Could; 3] = [Could::TellAndAvert, Could::NotTell, Could::NotAvert];
}

impl From<Knew> for Could {
    /// For one that could have averted it, if it could tell.
    fn from(knew: Knew) -> Could {
        if knew.could_tell() { Could::TellAndAvert } else { Could::NotTell }
    }
}

/// What the one that was harmed had to do with it (#133, #182, #370). `KnewAndCame` is to have agreed, or to have come when the danger was there; whoever was there first and goes on is `WentOnKnowing` (#431). In law: nothing, volenti, a failure to mitigate, contributory fault, and a threat it might have given in to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Victim { NoPart, KnewAndCame, LetItGrow, LeftUnguarded, CouldGiveIn, WentOnKnowing }

impl Victim {
    pub(super) const ALL: [Victim; 6] = [Victim::NoPart, Victim::KnewAndCame, Victim::LetItGrow, Victim::LeftUnguarded, Victim::CouldGiveIn, Victim::WentOnKnowing];
}

/// In whose care the source of a harm is (#289).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum HeldBy { Nobody, Kept, Neglected }

/// Everything is one of three (#188).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Being { Robot, Drone, Good }

/// How whoever had a drone or a thing has come to be without it, or hasn't (#414, #419–#422, #427, #430).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Gone { HasIt, Died, LeftIt, HandedOver, LentIt, Robbed, TakenOnADoubt }

impl Gone {
    pub(super) const ALL: [Gone; 7] = [Gone::HasIt, Gone::Died, Gone::LeftIt, Gone::HandedOver, Gone::LentIt, Gone::Robbed, Gone::TakenOnADoubt];
}

/// What whoever has it now took on: it didn't know of the danger; it knew, and plainly couldn't stand for it (#566); or it knew and could.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(super) enum Next { DidntKnow, HasNothing, Good }

impl Next {
    pub(super) fn frees(self) -> bool {
        match self {
            Next::Good => true,
            Next::DidntKnow | Next::HasNothing => false,
        }
    }
}

impl From<bool> for Next {
    /// for the checks that ask only whether it knew
    fn from(knew: bool) -> Next {
        if knew { Next::Good } else { Next::DidntKnow }
    }
}

/// A word whose values can be gone through by their place in the list, for the checks that go through all cases.
pub(super) trait Word: Copy + 'static {
    const EACH: &'static [Self];
}

/// The value in that place.
pub(super) fn pick<T: Word>(place: impl TryInto<usize>) -> T {
    T::EACH[place.try_into().ok().expect("a place in the list")]
}

macro_rules! words {
    ($($name:ident { $($value:ident),+ })+) => { $(impl Word for $name { const EACH: &'static [Self] = &[$($name::$value),+]; })+ };
}

words! {
    On { Robot, Drone, Thing }
    Why { Danger, AtOnesThing, ForItsSake }
    Is { Surely, DoubtByWrong, Doubt, SurelyNot }
    Doing { OwnWrong, NoWrong, WithoutLeave }
    Worse { No, Perhaps, Surely }
    Force { Hold, ForGood, Harm, Kill }
    Wanted { ItsOwn, SharedWell, ThirdsRoom, ThirdsBread, TheOthers }
    First { Itself, TheOther, NotSure }
    GivenTo { Nobody, Itself, TheOther }
    Whose { Nobodys, Holders, Askers, Thirds, Untold }
    How { NotInHand, InOwnRight, ByWrong, GoodFaith, ByTheOwner, Gift }
    Sort { Loaf, Place, Part }
    Act { Use, Have, KeepForOwner }
    Debt { Nothing, ForAWrong, InWantByIt }
    Came { OwnAct, ByForce, ByLeave, ByNobody, Brought }
    Clear { Surely, Perhaps, Not }
}

/// What is acted on (conduct).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum On { Robot, Drone, Thing }

/// Why anything is done to it: it is a danger; it is at a thing of whoever acts (a thing: it is to be used); for its own sake.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Why { Danger, AtOnesThing, ForItsSake }

/// Is that so? A pause is a doubt that its own wrong made: it had attacked (#169).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Is { Surely, DoubtByWrong, Doubt, SurelyNot }

/// Whose doing it is. At a thing `NoWrong` is the owner's act, or a leave of its that still runs; `WithoutLeave` is neither that nor a wrong of its own: a wave brought it (#288), or its leave is over (#550). A danger that is `WithoutLeave` is one where that is open.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Doing { OwnWrong, NoWrong, WithoutLeave }

/// Would it be left worse than without the act that brought it there?
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Worse { No, Perhaps, Surely }

/// What is done to it. `Hold` is to hold, put out or put aside, and of a thing to use it without spoiling it; `ForGood` is to hold it for good, and of a thing to use it up.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Force { Hold, ForGood, Harm, Kill }

/// What two want at once (#249).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Wanted { ItsOwn, SharedWell, ThirdsRoom, ThirdsBread, TheOthers }

/// Who surely was first. `NotSure` is both that nobody knows and that they began together: neither can say it was first (#231).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum First { Itself, TheOther, NotSure }

/// To whom the third one gave it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum GivenTo { Nobody, Itself, TheOther }

/// Whose a thing is, seen from its holder and whoever asks for it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Whose { Nobodys, Holders, Askers, Thirds, Untold }

/// How its holder has it. `InOwnRight` takes in good faith on old land, which is title as far as anybody can tell (#223). `ByTheOwner` is by its owner's act, or by a leave that still runs; whoever has no more than a leave that is over has it in `GoodFaith` (#550).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum How { NotInHand, InOwnRight, ByWrong, GoodFaith, ByTheOwner, Gift }

/// What sort of thing: what is used up; a place, or whatever keeps one alive as a place does while it does nothing, such as a coat in the cold (#533); a part that its holder argues with.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Sort { Loaf, Place, Part }

/// What whoever asks would do with it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Act { Use, Have, KeepForOwner }

/// What the holder, or who gave it to the holder, owes whoever asks.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Debt { Nothing, ForAWrong, InWantByIt }

/// How somebody came to be in another's room (#247).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Came { OwnAct, ByForce, ByLeave, ByNobody, Brought }

/// How clear it is that there is a danger, or that a guardian failed its drone (#190).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Clear { Surely, Perhaps, Not }
