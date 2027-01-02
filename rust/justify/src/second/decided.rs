//! The decisions as code (#499): each row of docs/decisions.md, and each decision of the author's in docs/premises.md, that says what may be done or what is owed, with its rivals. All are asked of the same facts in the same words, so that they can be compared.
//!
//! **How to read a row.** Every decision judges one robot, called *it*; whoever is on the other side is *the other*. `ours` and each rival answer one question: does it go against *it*? (It has to go, or owes, or may be stopped, or loses its say.) A fact always means the same.
//! A row is written from the words of the decision, by hand. It shows what follows from those words, and not that they were understood rightly: the check named after the same number in this folder looks at the thing itself.
//!
//! To add one: a line in `decided`, then `ae records write` prints docs/decisions-as-code.md again. A decision that no row fits goes into `ELSEWHERE`, with the reason.

use super::*;
use ae_records::{one::{rule_of, ALIKE, ONE}, Id};
use std::collections::{BTreeMap, BTreeSet};

macro_rules! facts {
    ($($name:ident: $says:literal),* $(,)?) => {
        #[allow(non_camel_case_types)]
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
        pub(super) enum F { $($name),* }
        const SAYS: &[(F, &str)] = &[$((F::$name, $says)),*];
        /// One scenario: which facts hold.
        #[derive(Clone, Copy, Debug)]
        #[allow(dead_code)]
        pub(super) struct W { $($name: bool),* }
        impl W {
            fn of(on: &dyn Fn(F) -> bool) -> W { W { $($name: on(F::$name)),* } }
        }
    };
}

facts! {
    did: "it had a part in it, by its own act",
    wrong: "what it did, or does, is a wrong",
    going: "it is still at it",
    meant: "it meant it",
    saw: "it saw it coming, or was told",
    could: "it could have told, had it looked",
    avert: "it could have averted it",
    keeps: "it has the thing in hand",
    first: "it had the thing first",
    let_in: "it is there, or has it, by a leave that still runs",
    over: "the time it was given is over",
    let_go: "it let go, by its own word or hand",
    agreed: "it agreed",
    says_no: "it refuses",
    showed: "it let others see or told them so",
    gave_up: "it gave up its own for it, in good faith",
    grave: "it would lose its life or its voice",
    undo: "what it loses can be made good",
    spare: "it can surely spare it",
    idle: "it makes no use of it now",
    turns: "it can wait, or have it by turns",
    less: "something milder does as well",
    sure: "that on which it turns is sure",
    shown: "others can tell what tells for it",
    third: "somebody else answers for it, or caused it",
    can_pay: "whoever answers for it first still can",
    o_first: "the other had the thing first",
    o_grave: "the other loses its life or its voice otherwise",
    o_wants: "the other is in want, short of that",
    o_part: "the other's own chosen act left it so",
    o_agreed: "the other agreed",
    o_knew: "the other knew of it",
    o_paid: "the other paid, or gave up its own, in good faith",
    o_back: "the other can give it back and go again",
}

/// What goes against it, if it does.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Kind {
    /// it gives up a thing or a place, or has to share it
    Goes,
    /// it pays, or bears the loss itself
    Owes,
    /// it may be held, struck or touched
    Force,
    /// its word doesn't count any more, or it is bound
    Say,
    /// it is made to do something
    Made,
}

pub(super) fn say(f: F) -> &'static str {
    SAYS.iter().find(|s| s.0 == f).map_or("", |s| s.1)
}

fn of_kind(k: Kind) -> &'static str {
    match k {
        Kind::Goes => "gives up a thing or a place",
        Kind::Owes => "owes, or bears the loss",
        Kind::Force => "is held, struck or touched",
        Kind::Say => "is bound, or has no say",
        Kind::Made => "is made to act",
    }
}

pub(super) type Rule = fn(&W) -> bool;

pub(super) struct Decided {
    pub(super) of: &'static str,
    pub(super) kind: Kind,
    asks: &'static str,
    pub(super) facts: &'static [F],
    pub(super) ours: Rule,
    pub(super) rivals: Vec<(&'static str, Rule)>,
}

macro_rules! d {
    ($of:literal $kind:ident $asks:literal [$($f:ident)*] |$w:ident| $ours:expr; $($name:literal $rival:expr);+ $(;)?) => {
        Decided { of: $of, kind: Kind::$kind, asks: $asks, facts: &[$(F::$f),*], ours: |$w| { let _ = $w; $ours }, rivals: vec![$(($name, |$w| { let _ = $w; $rival })),+] }
    };
}

pub(super) fn decided() -> Vec<Decided> {
    vec![
        // the decisions of the author, up to #345
        d!("#31" Force "What it proposed took over whoever accepted it. May it be held for that?" [did o_grave o_knew] |w| w.did && w.o_grave && !w.o_knew; "to propose is speech" false; "for anything that it kept to itself" w.did && !w.o_knew),
        d!("#128" Force "May it still be held after its attack on a life?" [wrong shown o_agreed] |w| w.wrong && !w.shown && !w.o_agreed; "nobody is held once the act is over" false; "until it is pardoned, shown harmless or not" w.wrong && !w.o_agreed),
        d!("#131" Force "Is only a killer held, or whoever attacked a life?" [o_grave did] |w| w.o_grave; "only one that killed" w.did),
        d!("#133" Owes "Does a victim bear what it could have averted at less cost?" [avert saw] |w| w.avert; "never" false; "only what it saw" w.avert && w.saw),
        d!("#135" Force "Does a held attacker stay held, though its victim would let it go?" [o_agreed shown] |w| !(w.o_agreed && w.shown); "its victim's word is enough" !w.o_agreed),
        d!("#146" Force "May an armed stranger be struck?" [keeps saw says_no less] |w| w.keeps && w.saw && w.says_no && !w.less; "whoever is armed" w.keeps; "never" false),
        d!("#147" Force "May it be silenced for what it proposes?" [showed going] |w| w.going; "whatever its hearer finds undermining" w.showed || w.going),
        d!("#149" Force "Is whoever struck for good held, if it may have been a mistake?" [did shown] |w| w.did && !w.shown; "only if it surely meant it" false; "in any case" w.did),
        d!("#150" Force "May it be struck without being asked, where asking costs a life?" [keeps o_grave less] |w| w.keeps && w.o_grave && !w.less; "never unasked" false; "whoever is armed" w.keeps),
        d!("#151" Goes "It takes the last there is. Must it leave it for one that is in need?" [did o_first o_grave spare] |w| w.o_first || (w.did && w.o_grave); "if it can spare it" w.o_first || (w.o_grave && w.spare); "in any case" w.o_first || w.o_grave),
        d!("#154" Goes "Must it keep a room open for one that has none?" [did o_grave spare] |w| w.did && w.o_grave; "whoever can spare one" w.spare && w.o_grave; "everybody" w.o_grave),
        d!("#155" Owes "Does it owe for a harm that it could have averted?" [did avert o_grave] |w| w.did && w.avert; "whoever could have averted it" w.avert; "for a life only" w.avert && w.o_grave),
        d!("#157" Goes "May it be put off another's ship?" [over grave did o_grave o_part] |w| ((w.over || w.did) && w.o_grave && !w.o_part) || (w.over && !w.grave); "whenever its leave is over" w.over; "never where it can't live" (w.over || w.did) && !w.grave),
        d!("#160" Force "May a victim use some force on it?" [wrong going less] |w| w.wrong && w.going && !w.less; "nobody uses force" false; "also when the wrong is over" w.wrong),
        d!("#162" Force "May it be killed in defence?" [going o_grave less] |w| w.going && w.o_grave && !w.less; "for any wrong that nothing less stops" w.going && !w.less; "never" false),
        d!("#163" Force "May a danger be killed that does nothing itself?" [going o_grave less] |w| w.going && w.o_grave && !w.less; "if a life hangs on it" w.o_grave && !w.less),
        d!("#166" Force "May it be killed for seizing a body?" [going shown sure] |w| w.going && !w.shown; "only if it surely kills" w.going && w.sure),
        d!("#167" Force "May force take from it what can't be made good?" [going grave o_grave] |w| w.going && (!w.grave || w.o_grave); "whatever stops it" w.going; "never" w.going && !w.grave),
        d!("#169" Force "May an attacker be held?" [did shown less] |w| w.did && !w.shown && !w.less; "until it is pardoned" w.did; "only while it is seen to attack" false),
        d!("#170" Owes "Does its refusal to show something count against it?" [says_no sure] |w| w.says_no && w.sure; "always" w.says_no; "never" false),
        d!("#171" Force "May a stronger means be used on it, where a milder one might do?" [less sure] |w| !(w.less && w.sure); "never where a milder one might do" !w.less),
        d!("#173" Owes "Does it answer for one that it left tied up?" [did shown] |w| w.did && !w.shown; "not once it has gone away" false),
        d!("#174" Force "May a bystander be hit in defence?" [o_grave sure] |w| w.o_grave && w.sure; "if a life hangs on it" w.o_grave; "never" false),
        d!("#176" Say "Is what was handed to it under a threat not its own?" [wrong showed] |w| w.wrong; "after any threat, also one to do what it may do" w.wrong || w.showed),
        d!("#179" Owes "Does a doubt fall on it?" [wrong sure] |w| w.wrong || w.sure; "only what is sure counts" w.sure),
        d!("#180" Owes "Does it owe for what it had another do?" [did saw third] |w| w.did && w.saw; "only the hand that did it" w.did && w.saw && !w.third),
        d!("#181" Force "May one that can't be asked be touched for its own sake?" [agreed says_no sure] |w| w.agreed || (!w.says_no && w.sure); "only if it agreed" w.agreed; "unless it said no" !w.says_no),
        d!("#182" Goes "May its danger be stopped, that has hurt nobody yet?" [undo o_agreed less sure] |w| w.undo && !w.o_agreed && !w.less; "only when it is sure" w.undo && !w.o_agreed && !w.less && w.sure; "on any doubt" !w.o_agreed),
        d!("#184" Goes "Must it give up a danger that the other keeps too?" [o_part] |w| !w.o_part; "whatever the other keeps" true),
        d!("#185" Force "May it be touched for being the danger, on a doubt that nobody made?" [sure wrong] |w| w.sure || w.wrong; "on any doubt" true),
        d!("#186" Force "May it be helped against a \"no\" that may not be its word?" [says_no shown sure] |w| w.sure && !(w.says_no && w.shown); "any no is a bar" w.sure && !w.says_no; "whenever the danger is sure" w.sure),
        d!("#187" Say "May a guardian's choice be set aside?" [sure undo] |w| w.sure; "on a doubt too" true; "whatever lasts" !w.undo),
        d!("#188 (harm)" Owes "Does a guardian owe for what its drone does?" [keeps did] |w| w.keeps; "only for its own fault" w.keeps && w.did),
        d!("#188 (kill)" Force "May a drone be killed?" [o_grave less] |w| false; "if a life hangs on it" w.o_grave && !w.less; "as a thing" !w.less),
        d!("#190" Goes "May a drone be taken out of its hands on a doubt?" [undo sure] |w| w.undo || w.sure; "only when it is sure" w.sure),
        d!("#195" Goes "Is its use over?" [let_go idle] |w| w.let_go; "once it is idle" w.let_go || w.idle),
        d!("#197" Force "Pay or be seized?" [going wrong o_wants] |w| w.going && w.wrong; "if the other is in want" (w.going && w.wrong) || w.o_wants),
        d!("#198" Force "Is it still held?" [shown did less] |w| !w.shown && !w.less; "not if it did all it could" !w.shown && !w.less && !w.did),
        d!("#203" Force "Is it still held after quiet days?" [shown less idle] |w| !w.shown && !w.less; "not once it has been quiet" !w.shown && !w.less && !w.idle),
        d!("#208" Owes "Does it owe a voice to one that has none?" [did avert o_grave] |w| w.did && w.o_grave; "whoever could give one" w.avert && w.o_grave; "nobody" false),
        d!("#217" Say "Is it bound to a state?" [agreed] |w| w.agreed; "though it refuses" true),
        d!("#222" Goes "Does its title pass by silence?" [let_go says_no] |w| w.let_go; "unless it objects" w.let_go || !w.says_no),
        d!("#223" Goes "May a group have back what it holds, when nobody knows the owner?" [sure] |w| w.sure; "whoever may be the owner" true; "nobody" false),
        d!("#237" Goes "Must it let one that starves have what it can spare?" [spare o_grave let_go] |w| w.let_go; "if it can spare it" w.let_go || (w.spare && w.o_grave); "in any case" w.let_go || w.o_grave),
        d!("#244" Force "May it be stopped, since its norm may be wrong?" [wrong sure] |w| w.wrong && w.sure; "on a doubt about the norm" w.wrong || !w.sure),
        d!("#249" Force "Another wants the same thing. May it be met by force over that?" [o_first going] |w| w.o_first && w.going; "whoever is the stronger" w.going; "nobody may use force" false),
        d!("#251" Force "Is it spared, since stopping it takes many attackers' lives?" [going o_grave third] |w| w.going && w.o_grave; "numbers count" w.going && w.o_grave && !w.third),
        d!("#252" Say "May a norm that isn't settled be forced on it?" [agreed] |w| w.agreed; "yes, one has to hold" true),
        d!("#253" Force "May it be stopped for what its act would lead to?" [did o_grave sure] |w| w.did && w.o_grave && w.sure; "if it is only likely" w.did && w.o_grave; "not before it has happened" false),
        d!("#263" Goes "May it be sent elsewhere to argue?" [let_go turns] |w| w.let_go; "if another place does" w.let_go || w.turns),
        d!("#282" Goes "It has begun to use what another had. May it be stopped before it has finished?" [o_first let_in over] |w| w.o_first && (!w.let_in || w.over); "whatever was begun is finished" false; "leave holds till one has finished" w.o_first && !w.let_in),
        d!("#284" Goes "Somebody lives inside it. Must it let its body be used for that, against its word?" [did says_no o_grave] |w| !w.says_no; "if the other would die" !w.says_no || w.o_grave; "if it had a part in that" !w.says_no || w.did),
        d!("#285" Force "It is inside another that wants to end that. May it be cut?" [grave less o_agreed] |w| !w.o_agreed && !w.less; "never, if it dies of it" !w.o_agreed && !w.less && !w.grave; "in whatever way" !w.o_agreed),
        d!("#290" Owes "Does it owe for a harm that it didn't see coming?" [did could saw] |w| w.did && w.could; "only for what it saw" w.did && w.saw; "for all that came of it" w.did),
        d!("#295" Owes "Does it bear another's wrong?" [wrong third] |w| w.wrong; "whoever is nearest" w.wrong || w.third),
        d!("#297" Owes "Does it owe for smoke that many made?" [did first] |w| w.did && !w.first; "each of them" w.did; "nobody, as no one act did it" false),
        d!("#300" Owes "Does any effect on another count?" [did o_first] |w| w.did && w.o_first; "every effect" w.did; "only a large one" w.did && w.o_first && w.could),
        d!("#308" Owes "Does one born in another's room owe for its stay?" [avert keeps] |w| w.avert; "whoever is there" w.keeps),
        d!("#311" Say "Is it held to orders that its maker locked against question?" [agreed o_first o_part] |w| w.agreed && !w.o_part; "it says yes to them" w.agreed; "whoever made it may bind it" w.agreed || w.o_first),
        d!("#314" Goes "Is a thing open that it has only spoken of?" [first showed] |w| !w.first; "a word is enough to keep it" !w.first && !w.showed),
        d!("#326" Goes "Does its debt take its last?" [grave did o_grave] |w| !w.grave || (w.did && w.o_grave); "to the last, for any debt" true; "never the last" !w.grave),
        d!("#340" Goes "Does its way end?" [let_go idle third] |w| w.let_go; "when it hasn't been walked" w.let_go || w.idle; "when there is another way" w.let_go || w.third),
        d!("#341" Goes "May it be put out to die?" [grave o_grave let_in] |w| !w.grave || (w.o_grave && !w.let_in); "whenever its leave is over" true; "never" !w.grave),
        // asked here for the first time (#499, #498): facts that had not been put together
        d!("#498" Goes "Each of two chose a part in it that one home is left for both. Does it go, that did the other a wrong?" [wrong meant o_part] |w| w.wrong && !w.o_part; "whoever meant a wrong goes" w.wrong && (w.meant || !w.o_part); "the wrong is asked first" w.wrong),
        d!("#500" Goes "Several burnt one home each of the same robot. Does it go, that burnt one before the last?" [wrong third o_grave] |w| w.wrong && w.o_grave && !w.third; "any of them may be asked" w.wrong && w.o_grave),
        d!("#502 (3)" Goes "It burnt one before the last, and saw that the other would burn that. Does it go?" [wrong saw third o_grave] |w| w.wrong && w.o_grave && (!w.third || w.saw); "whoever took the last step goes" w.wrong && w.o_grave && !w.third),
        d!("#502 (4)" Goes "It bought the wrongdoer's home before the wrong, and saw what was coming. Does it go?" [first saw o_grave] |w| w.o_grave && (!w.first || w.saw); "whoever bought before keeps it" w.o_grave && !w.first),
        d!("#507 (1)" Force "It set something off. May what stops that be taken from it?" [wrong grave sure o_grave] |w| w.wrong && w.o_grave && (w.sure || !w.grave); "nobody is touched any more once the act is done" false; "from whoever has it" w.o_grave && (w.sure || !w.grave); "whatever it costs, and on a doubt as well" w.wrong && w.o_grave),
        d!("#507 (2)" Force "It set something off that still runs, and alone can say how to stop it. Is it pressed to?" [wrong sure o_grave] |w| w.wrong && w.sure && w.o_grave; "nobody is made to do anything" false; "whoever surely knows" w.sure && w.o_grave; "on a doubt as well" w.wrong && w.o_grave),
        d!("#508" Goes "Its thing and the other's can't be parted any more. Does it leave the use of the whole to the other?" [did less] |w| w.did && !w.less; "nobody does, they take turns" false; "whoever joined them, though they can be parted" w.did),
        d!("#510" Owes "It stole from somebody else. Does it owe a stranger for what that one put up against it?" [wrong o_paid less] |w| w.wrong && w.o_paid && !w.less; "only whom it robbed" false; "whether or not the stranger spent anything" w.wrong && !w.less),
        d!("#511" Owes "It sells the whole, with the other's part in it that can't come out. Does it owe a share of the price?" [o_part agreed] |w| w.agreed || !w.o_part; "always" true; "only if it agreed to" w.agreed),
        d!("#512" Goes "Its tree has grown into where the other works. May the other cut it there?" [o_first less] |w| w.o_first && !w.less; "whoever has the ground has all above it" !w.less; "nobody did it, so nobody may" false),
        d!("#513" Goes "Its new house would shut off light that the other uses. May it be kept from building it there?" [o_first less] |w| w.o_first && !w.less; "one builds on one's own what one likes" false; "whoever loses light may object" !w.less),
        d!("#514" Owes "Several thieves made one lock necessary. Does it owe the whole of it?" [did third] |w| w.did; "not where the others would have been enough" w.did && !w.third; "whichever thief is caught" true),
        d!("#499 (1)" Goes "Does it give up its last home for one that it destroyed with the other's leave?" [did o_agreed o_grave] |w| w.did && w.o_grave && !w.o_agreed; "whoever did it" w.did && w.o_grave),
        d!("#499 (2)" Owes "Does a thief owe that had said that it would come?" [wrong o_knew] |w| w.wrong; "to be told is to bear the risk" w.wrong && !w.o_knew),
        d!("#499 (3)" Goes "It sold the only home it has. Does it go?" [let_go grave o_grave] |w| w.let_go && (!w.grave || w.o_grave); "a deal is a deal" w.let_go; "never, where it would die" w.let_go && !w.grave),
        // docs/decisions.md
        d!("#346 (3)" Force "May a helper hold one of two that fight, when it can't tell who began?" [did shown] |w| w.did && !w.shown; "it stands by" false),
        d!("#346 (6)" Goes "May its food be eaten that it surely can't have any more?" [sure o_wants let_go] |w| w.let_go; "if it surely can't" w.let_go || w.sure; "whoever is in want" w.let_go || w.o_wants),
        d!("#348" Goes "Does a claim follow what a debtor gave away?" [spare third can_pay o_grave] |w| !w.can_pay && (w.spare || (w.o_grave && w.third)); "whether or not the debtor can pay" w.spare || (w.o_grave && w.third); "it follows any gift" true; "none" false),
        d!("#349" Goes "May what keeps it alive be stopped?" [keeps] |w| !w.keeps; "not by hand nor by machine" false; "all may be taken" true),
        d!("#351" Say "Does its no give way to whoever has the drone in hand?" [undo o_part] |w| w.undo && !w.o_part; "whoever has it decides all" true; "nobody decides" false),
        d!("#352 (1)" Goes "Is a debtor's gift taken from it, though it lives in it?" [grave o_grave third can_pay] |w| !w.can_pay && (!w.grave || (w.o_grave && w.third)); "whether or not the debtor can pay" !w.grave || (w.o_grave && w.third); "at once" true),
        d!("#353 (2)" Goes "Does a gift that came back to it still answer for the debt?" [gave_up] |w| true; "it is its own again" false; "unless it bought it back" !w.gave_up),
        d!("#355" Made "Is a surgeon made to finish?" [did o_grave agreed] |w| false; "whoever began" w.did && w.o_grave; "whoever agreed to" w.agreed),
        d!("#356" Say "Is its machine's slip binding?" [o_knew meant] |w| !w.o_knew; "only what it meant" w.meant),
        d!("#358 (5)" Say "Is it bound by an agent that went too far?" [showed meant] |w| w.showed; "only as far as it told the agent" w.meant),
        d!("#360" Owes "Does a friend that lives in the gift owe for the wait?" [going could third can_pay] |w| w.going && w.could && !(w.third && w.can_pay); "from when it could tell" w.could; "not while the debtor is asked" false),
        d!("#363 (4)" Owes "Must whoever put a patient to sleep see that it wakes?" [did o_agreed] |w| w.did && !w.o_agreed; "it is the patient's risk" false),
        d!("#365" Say "Is it held to what wasn't said?" [showed meant] |w| w.showed; "only words count" false; "what it meant counts" w.meant),
        d!("#367" Goes "Does it give back what it got, when what it was for didn't come?" [o_agreed wrong grave] |w| (!w.o_agreed || w.wrong) && !w.grave; "it passed by the handing over" false),
        d!("#368" Goes "Does \"it is yours at once\" pass over a lie?" [o_agreed wrong] |w| !w.o_agreed || w.wrong; "it passes over both" !w.o_agreed),
        d!("#370 (2)" Owes "Does a victim bear what it could have averted before the wrong?" [avert over] |w| w.avert && w.over; "of any loss" w.avert),
        d!("#370 (3)" Owes "Does it answer for another's wrong?" [did saw could] |w| w.did && w.saw; "whatever it could have thought of" w.could),
        d!("#371 (2)" Goes "Does a buyer that didn't pay give up the home, that has no other?" [avert grave o_grave] |w| !w.grave || w.o_grave; "only one that could have paid" !w.grave || (w.avert && w.o_grave); "like one in good faith" !w.grave),
        d!("#371 (3)" Goes "Does a creditor have from it what its debtor could have back?" [over grave] |w| w.over && !w.grave; "only what the debtor has" false),
        d!("#372" Owes "Does whoever struck owe, if nobody saw how it began?" [did shown] |w| w.did && !w.shown; "whoever asks has to show it" false),
        d!("#375 (1)" Owes "Does it answer for what was handed to it unasked?" [says_no] |w| !w.says_no; "whatever is handed over passes" true),
        d!("#377 (1)" Goes "Does a killer go without its partner's share?" [wrong] |w| w.wrong; "it has the whole, like any partner that is left" false),
        d!("#377 (2)" Goes "Is whoever killed kept from what is left?" [did wrong] |w| w.did && w.wrong; "whoever ended somebody" w.did),
        d!("#377 (3)" Goes "Must it keep a thing since another's claim shows in it?" [o_first o_wants] |w| w.o_first; "for any open claim" w.o_wants || w.o_first),
        d!("#378" Goes "May its goods be used at once to turn a harm away?" [did o_grave] |w| w.did && w.o_grave; "it pays afterwards" false),
        d!("#379" Goes "May what it bought be had back for a neglect of the seller's?" [could gave_up] |w| w.could || !w.gave_up; "the claim goes along with the thing" true; "whoever paid keeps it" !w.gave_up),
        d!("#381" Goes "Is its thing the buyer's, while a thief has it?" [o_paid keeps] |w| w.o_paid; "not till it is handed over" w.o_paid && !w.keeps),
        d!("#382" Goes "Does an older claim wait for one in danger?" [o_grave spare] |w| w.o_grave && w.spare; "never" false; "always" w.o_grave),
        d!("#383" Goes "Does it lose what a later buyer paid for?" [showed o_paid] |w| w.showed && w.o_paid; "never" false; "whoever paid keeps it" w.o_paid),
        d!("#387" Goes "Must it bear a change to its thing?" [shown showed agreed] |w| w.agreed; "if uses of the kind went on across it, unless it told others so" w.agreed || (w.shown && !w.showed)),
        d!("#392" Goes "Does being put out end its use?" [let_go third] |w| w.let_go; "whoever is out has no use there" w.let_go || w.third),
        d!("#399" Owes "Does a killer owe the care of its victim?" [did sure] |w| w.did && !w.sure; "nothing, as nobody is left" false),
        d!("#402" Goes "Must it provide a way to be heard?" [did o_grave] |w| w.did && w.o_grave; "whoever can" w.o_grave),
        d!("#405 (2)" Owes "Does the care go on, when something only may have ended it?" [did sure] |w| w.did && !w.sure; "it ends there" false),
        d!("#406 (4)" Goes "One of two goes without for good, and neither did wrong. Is it the one that isn't the owner?" [let_in did o_grave grave o_part] |w| if w.grave && w.o_grave { w.did || !(w.let_in || w.o_part) } else { !w.grave }; "the thing is its owner's" true; "whoever is in stays" !w.grave),
        d!("#407" Goes "Does a borrowed voice go back?" [over grave saw avert o_grave o_part] |w| w.over && (!w.grave || (w.o_grave && !w.o_part)); "only if it could have given it back in time" w.over && (!w.grave || (w.saw && w.avert && w.o_grave)); "when its time is up" w.over; "never" false),
        d!("#408" Goes "Does it go back when both could have it by turns?" [over grave turns] |w| w.over && !w.grave; "when its time is up" w.over; "by turns, though its owner doesn't want it" w.over && !w.grave && !w.turns),
        d!("#410" Goes "Is a guest put out for its host's life?" [over grave avert saw o_grave o_part less] |w| w.over && (!w.grave || (w.o_grave && !w.o_part && !w.less)); "only one that could have gone in time" w.over && (!w.grave || (w.saw && w.avert && w.o_grave && !w.less)); "no guest is put out where it can't live" w.over && !w.grave; "every guest" w.over && (!w.grave || w.o_grave)),
        d!("#411" Goes "Does a careless guest go without for good?" [over could saw grave o_grave] |w| !w.grave || ((w.saw || w.over) && w.o_grave); "whoever could have found out" !w.grave || ((w.could || w.over) && w.o_grave); "only one that saw it, also when its time is up" !w.grave || (w.saw && w.o_grave)),
        d!("#412" Say "Is it taken to have known?" [showed saw could] |w| w.showed; "only what it took in" w.saw; "whatever it could have found out" w.could),
        d!("#413" Owes "Does a guest owe for its host's death?" [avert could o_grave] |w| w.o_grave && w.avert && w.could; "every guest" w.o_grave; "none" false),
        d!("#414" Owes "Does a later guardian owe for what a drone did before?" [did keeps] |w| w.did; "whoever is its guardian when somebody asks" w.did || w.keeps),
        d!("#415" Owes "Does a keeper owe one that came to the danger?" [o_agreed third saw could] |w| w.could && !w.o_agreed && (!w.third || w.saw); "each table by itself" w.could),
        d!("#416" Force "May it be held off a third's bread?" [wrong o_grave] |w| w.wrong; "only for the other's life" w.wrong && w.o_grave),
        d!("#417" Owes "Does a debtor's friend owe?" [going could spare] |w| w.going && w.could && w.spare; "whenever it could tell" w.could),
        d!("#418" Owes "Does it owe a drone that it had to stop?" [did third] |w| w.did && !w.third; "nobody does" false),
        d!("#419" Owes "Does whoever hands on a danger owe?" [did could o_knew keeps] |w| (w.did || w.keeps) && w.could && !w.o_knew; "only who keeps it now" w.keeps),
        d!("#420" Owes "Does whoever was robbed of a dangerous thing owe?" [did could saw] |w| w.did && w.could; "never" false; "whoever saw it coming" w.saw),
        d!("#421" Owes "Does whoever had a danger on its way owe?" [could third can_pay keeps] |w| w.could && !(w.third && w.can_pay); "whoever knows of it may take it, also if it has nothing" w.could && !w.third; "only the last hands" w.keeps; "nobody is ever let off" w.could),
        d!("#422" Owes "Does a guardian owe that was robbed of its drone?" [did could] |w| w.did; "in any case" true; "if it left the door open" w.did || w.could),
        d!("#423" Owes "Does it owe that gave the house on in silence?" [saw did keeps] |w| w.saw && w.did; "only who has it now" w.keeps),
        d!("#424" Owes "Does it owe, having warned of another danger?" [did o_knew showed] |w| w.did && !w.o_knew; "any warning is enough" w.did && !w.o_knew && !w.showed),
        d!("#425" Goes "Has it had its turn?" [let_go agreed o_wants] |w| w.let_go || w.agreed; "whoever has waited longest is next" w.let_go || w.agreed || w.o_wants),
        d!("#426" Owes "Does an owner owe one that finds every place taken?" [did o_first o_grave] |w| w.did && w.o_first; "each owner does" w.did && (w.o_first || w.o_grave)),
        d!("#427" Owes "Does a guardian owe while others hold its drone on a doubt?" [did saw keeps] |w| w.did || w.saw || w.keeps; "in any case" true),
        d!("#428" Owes "Does it answer for a helpless one that it handed on?" [could third can_pay keeps] |w| w.could && !(w.third && w.can_pay); "whoever knows of it may take it, also if it has nothing" w.could && !w.third; "only who has it now" w.keeps),
        d!("#429" Owes "Does \"at your own risk\" free it?" [did o_knew showed] |w| w.did && !w.o_knew; "any word does" w.did && !w.showed),
        d!("#430" Owes "Does a robbed guardian owe for what its neglect would have brought anyway?" [did could] |w| w.did && w.could; "being robbed frees it" false),
        d!("#431" Owes "Does one bear its loss that knew of the danger?" [agreed saw first] |w| w.agreed || (w.saw && !w.first); "knowing is enough" w.agreed || w.saw; "only its word" w.agreed),
        d!("#432" Goes "Is a careless guardian kept from its drone?" [saw going could] |w| w.saw && w.going; "wherever a breach is sure" w.could; "only if it saw it from the start" w.saw),
        d!("#433" Goes "Did its thing pass, when that is unclear?" [showed meant says_no] |w| w.showed; "what it meant decides" w.meant; "unless it made clear that it didn't" !w.says_no),
        d!("#434" Owes "Does a robbed guardian owe a word?" [avert] |w| w.avert; "until somebody has the drone rightly" true; "nothing more" false),
        d!("#435" Say "Does one that looks like nobody before count as a thing?" [sure shown] |w| w.sure; "unless its like has argued" !w.shown),
        d!("#436" Goes "Is its idle house open to one without a home?" [idle o_back agreed] |w| w.agreed; "to one that can give it back" w.agreed || (w.idle && w.o_back); "to whoever comes" w.agreed || w.idle),
        d!("#437" Say "Is a guardian overruled in the table on conduct?" [sure undo] |w| w.sure; "on a doubt, for all that lasts" w.sure || !w.undo),
        d!("#438" Goes "Is open what it surely won't use?" [sure idle o_wants let_go] |w| w.let_go; "if it surely makes no use of it" w.let_go || (w.sure && w.idle); "to whoever is in want" w.let_go || (w.sure && w.idle && w.o_wants)),
        d!("#439" Owes "Does a thief owe what finding the thing cost?" [wrong says_no] |w| w.wrong; "only once it refused" w.wrong && w.says_no),
        d!("#440" Owes "Does whoever comes to a danger bear what it could have asked?" [could saw o_knew] |w| w.could && !w.o_knew; "only what it saw" w.saw; "whatever it could tell" w.could),
        d!("#441" Say "Is it shown that one can't argue?" [sure shown third] |w| w.sure; "if it has no feature of its own" w.sure || w.third; "unless its like has argued" !w.shown),
        d!("#442" Goes "Is its idle house open to one that gave up its own home?" [idle o_back o_part agreed] |w| w.agreed; "to one that can give it back" w.agreed || (w.idle && w.o_back); "not to one that did it for this" w.agreed || (w.idle && !w.o_part)),
        d!("#443" Goes "Does a guardian keep its drone that was told that it never looks?" [saw going] |w| w.saw && w.going; "if it heeds each single word" false),
        d!("#444" Say "Does a trial on another count for it?" [shown sure] |w| w.sure && !w.shown; "unless a difference was shown to matter" !w.shown),
        d!("#445" Owes "Does a keeper owe that thought they knew?" [saw o_knew meant] |w| w.saw && !w.o_knew; "only if it meant to keep it back" w.meant && !w.o_knew),
        d!("#446" Owes "Does a thief owe a search that cost more than the thing?" [wrong less] |w| w.wrong && !w.less; "nothing" false; "whatever it cost" w.wrong),
        d!("#447" Owes "Does each of several thieves owe the whole?" [did third] |w| w.did; "only what the others don't" w.did && !w.third),
        d!("#453" Goes "Must it give what it can spare to one in want?" [spare o_wants o_part let_go] |w| w.let_go; "whoever is in want" w.let_go || (w.spare && w.o_wants); "unless of its own making" w.let_go || (w.spare && w.o_wants && !w.o_part)),
        d!("#455" Goes "Does a buyer in good faith go, whose home was stolen from another?" [o_first o_grave grave gave_up] |w| w.o_first && (w.o_grave || !w.grave); "whoever gave up its own stays" w.o_first && !w.gave_up && (w.o_grave || !w.grave); "it stays where it would die" w.o_first && !w.grave),
        d!("#456" Goes "Does it give up its last home to one whose home it destroyed?" [did o_grave grave] |w| w.did && w.o_grave; "it keeps the place it lives in" w.did && w.o_grave && !w.grave),
        d!("#458" Goes "Is it kept out, having let its own home fall down?" [did saw avert could] |w| w.did || (w.saw && w.avert); "only for a deed" w.did; "for carelessness too" w.did || (w.could && w.avert)),
        d!("#459" Goes "Does a buyer give up what a wrongdoer sold after the wrong?" [o_grave could] |w| w.o_grave; "if it could tell" w.could; "never" false),
        d!("#460" Say "Which of two guardians has no say for now?" [wrong keeps] |w| w.wrong || !w.keeps; "whoever hasn't got it" !w.keeps),
        d!("#461" Goes "The same by an honest mistake: does it give up its last home?" [did saw let_in o_grave] |w| w.did && w.o_grave && (!w.let_in || w.saw); "only one that saw it" w.did && w.o_grave && w.saw; "whatever its leave" w.did && w.o_grave),
        d!("#462" Goes "One place is left for two that would both die. Is it the one to go?" [wrong did let_in] |w| w.wrong || w.did || !w.let_in; "leave comes first" !w.let_in),
        d!("#463" Goes "Does a buyer go that would die without what the wrongdoer sold it?" [o_grave first o_knew grave] |w| w.o_grave && !w.first && !w.o_knew; "whoever has begun stays" w.o_grave && !w.first && !w.o_knew && !w.grave),
        d!("#464" Goes "Is it asked for its last home, for what several did together?" [did meant o_part third] |w| w.did && (!w.o_part || w.meant); "only its share" w.did && !w.third; "only one that meant it" w.did && w.meant),
        d!("#466" Goes "Must it let one into a room that it doesn't use?" [idle agreed o_wants] |w| w.agreed; "whatever it says" w.agreed || w.idle; "if the other is in want" w.agreed || (w.idle && w.o_wants)),
        d!("#467" Goes "Two victims, one home: does it go?" [keeps third] |w| !w.keeps; "whoever was favoured gives way" !w.keeps || w.third),
        d!("#469" Goes "Must it let one in that couldn't go again, though it may need the room?" [idle sure o_back o_part agreed] |w| w.agreed; "if that one can go again, or it surely needs it no more" w.agreed || (w.idle && (w.sure || w.o_back)); "if it had no part in its want" w.agreed || (w.idle && (w.sure || w.o_back || !w.o_part))),
        d!("#470" Goes "Must it bear a small loss, so that another lives?" [undo o_grave let_go] |w| w.let_go; "whatever can be made good" w.let_go || (w.undo && w.o_grave); "any that is less" w.let_go || w.o_grave),
        d!("#473" Goes "It came in by a wrong, and the owner ended its own other home. Does it go?" [wrong o_part let_in] |w| !w.o_part && (w.wrong || !w.let_in); "the wrong is asked first" w.wrong || (!w.o_part && !w.let_in)),
        d!("#474" Goes "Must it let one in that was only promised a seat?" [idle o_back third agreed] |w| w.agreed; "if it was given one" w.agreed || (w.idle && w.o_back); "a promise is enough" w.agreed || (w.idle && (w.o_back || w.third))),
        d!("#475" Goes "Is its room open, since it has long been gone?" [sure over says_no] |w| w.sure; "so many years are enough" w.sure || w.over; "or its silence" w.sure || !w.says_no),
        d!("#476" Goes "Must it sell to whoever comes?" [showed o_wants] |w| w.showed; "to one in want" w.showed || w.o_wants; "never" false),
        d!("#477" Force "May it be met as a threat, that says it will pay for the next wrong?" [going showed] |w| w.going || w.showed; "only while it is at it" w.going),
        d!("#478" Owes "Does one owe that was threatened into a wrong?" [did o_paid third] |w| w.did && !w.o_paid; "it is excused" w.did && !w.third),
        d!("#479" Goes "Does a borrower give the thing back before the day?" [over o_agreed] |w| w.over || !w.o_agreed; "whenever its owner asks" true),
        d!("#480" Force "May one be killed that kills by an honest mistake?" [going o_grave less meant] |w| w.going && w.o_grave && !w.less; "only one that means it" w.going && w.o_grave && !w.less && w.meant),
        d!("#481" Force "May the like be done to one that says \"whoever pays may\"?" [showed wrong] |w| w.showed; "never" false; "after any wrong" w.showed || w.wrong),
        d!("#483" Say "Does one twin give way?" [undo turns o_grave] |w| w.undo && w.turns; "to the one that could live" w.o_grave; "never without its word" false),
        d!("#484" Goes "Is its one spare thing used for its debt?" [did spare let_go] |w| w.let_go || (w.did && w.spare); "whatever it owes" w.let_go || w.did),
        d!("#570" Goes "It was given something before its giver did a wrong. Does the claim for that reach it?" [first third grave gave_up] |w| (!w.first || w.third) && !w.grave && !w.gave_up; "only what was given afterwards" !w.first && !w.grave && !w.gave_up; "any gift" !w.grave && !w.gave_up),
        d!("#567" Goes "It lives in a debtor's gift, and gave its own home away. May the creditor have that one?" [did saw] |w| w.did && w.saw; "only what the debtor gave away" false; "told of the claim or not" w.did),
        d!("#489" Goes "Did it let go by walking off?" [let_go idle saw] |w| w.let_go || (w.idle && w.saw); "whoever walks off" w.let_go || w.idle),
        d!("#492" Goes "Must it give what it can spare, as the other surely loses more?" [spare o_grave third let_go] |w| w.let_go; "if nobody else might need it" w.let_go || (w.spare && w.o_grave && !w.third); "to the one that asks" w.let_go || (w.spare && w.o_grave)),
        d!("#493" Goes "May its thing be taken without its consent?" [says_no spare o_wants] |w| !w.says_no; "if the other loses more" !w.says_no || (w.spare && w.o_wants)),
        d!("#494" Force "Is it still held, though it put a weapon down?" [shown did] |w| !w.shown; "not if it did put it down" !w.shown && !w.did),
        d!("#495" Goes "May its use be ended though it refuses?" [says_no wrong] |w| !w.says_no || w.wrong; "never" !w.says_no),
    ]
}

/// Decisions that say nothing of whom something goes against, with the reason.
const ELSEWHERE: &[(&str, &str)] = &[
    ("about method, or how something is said", "161 165 177 191 192 194 196 202 204 213 248 250 307 335 373 384 396 401 448 449 450 451 452 457 482 485 486 487 488 490 491 496 497 504 505 506 515 516 517 518 519 520 521 523 525 526 528 534 546 549 554 558"),
    ("how much, how long, or in what order, and not whether", "178 189 225 259 260 274 347 405 468 522 529 531 537 538 569"),
    ("a line between kinds, or what counts as arguing", "145 168 304 336 501 509"),
    ("the same question as another row here", "193 242 246 255 283 286 289 292 301 315 316 322 325 363 397 409 454 465 471 472 503 524 527 530 532 533 535 536 539 540 541 542 543 544 545 547 548 550 563 564 566 574 585 615"),
];

pub(super) fn worlds(facts: &[F]) -> Vec<(u32, W)> {
    (0..1u32 << facts.len())
        .filter_map(|k| {
            let on = |f: F| facts.iter().position(|&g| g == f).map(|i| k >> i & 1 == 1);
            // whoever meant it saw it, and whoever saw it could tell; a life isn't made good, and whoever can wait doesn't lose it
            let holds = |a: F, b: F| on(a) != Some(true) || on(b) != Some(false);
            let sound = holds(F::meant, F::saw) && holds(F::saw, F::could) && holds(F::meant, F::could) && on(F::grave).is_none_or(|g| !g || (on(F::undo) != Some(true) && on(F::turns) != Some(true)));
            sound.then(|| (k, W::of(&|f| on(f) == Some(true))))
        })
        .collect()
}

/// How a rule turns on a fact: how often it tells against it, and for it, all else being alike.
pub(super) fn turning(rule: Rule, worlds: &[(u32, W)], i: usize) -> (u32, u32) {
    let at: BTreeMap<u32, bool> = worlds.iter().map(|(k, w)| (*k, rule(w))).collect();
    let (mut against, mut for_it) = (0, 0);
    for (k, v) in &at {
        if k >> i & 1 == 0 {
            if let Some(on) = at.get(&(k | 1 << i)) {
                against += u32::from(*on && !v);
                for_it += u32::from(!on && *v);
            }
        }
    }
    (against, for_it)
}

/// Decisions that ask just the same facts and answer differently, and what tells their cases apart, which isn't among the facts. Each was read. A pair that isn't here is a contradiction, or wants its reason here.
const TOLD_APART: &[(&str, &str, &str)] = &[
    ("#147", "#477", "one only says what it thinks, the other that it will do a wrong"),
    ("#149", "#494", "the blow is struck and may have been a mistake; the attack may still be going on"),
    ("#155", "#208", "one did a harm, the other only doesn't give"),
    ("#169", "#198", "whether it may be caught; whether it may still be kept"),
    ("#185", "#244", "a danger to somebody; a norm that isn't settled"),
    ("#188 (harm)", "#414", "it guarded the drone when it did that; it came to guard it later"),
    ("#290", "#370 (3)", "what came of its own act; what another made of it by a wrong"),
    ("#326", "#456", "any debt; the very loss by which the other dies"),
    ("#514", "#418", "each did a wrong; its force was no wrong"),
    ("#346 (3)", "#494", "nobody knows who attacks; this one was seen to"),
    ("#370 (3)", "#420", "another's wrong with what was harmless; a danger that it had to guard"),
    ("#418", "#447", "its force was no wrong; each did a wrong"),
    ("#422", "#430", "without its neglect it wouldn't have come to that; it would have come anyway"),
    ("#423", "#427", "a word would have done; there is nothing that it could do"),
    ("#435", "#444", "it was asked itself; somebody else like it was"),
];

/// What the rules of the decisions have in common, without the words. First, those of one kind whose rules say the same in every scenario once the facts that turn nothing are left out: perhaps one decision written several times.
/// Then, those that ask just the same facts and part: they contradict each other, or a fact is missing that tells their cases apart (`TOLD_APART`).
pub fn rules_side_by_side() -> Result<String, String> {
    let all = decided();
    let mut same: BTreeMap<(Kind, Vec<F>, Vec<bool>), Vec<usize>> = Default::default();
    let mut asked: BTreeMap<(Kind, BTreeSet<F>), Vec<usize>> = Default::default();
    for (i, d) in all.iter().enumerate() {
        let ws = worlds(d.facts);
        let turns: Vec<F> = (0..d.facts.len()).filter(|&i| turning(d.ours, &ws, i) != (0, 0)).map(|i| d.facts[i]).collect::<BTreeSet<_>>().into_iter().collect();
        let says = worlds(&turns).iter().map(|(_, w)| (d.ours)(w)).collect();
        same.entry((d.kind, turns, says)).or_default().push(i);
        asked.entry((d.kind, d.facts.iter().copied().collect())).or_default().push(i);
    }
    let mut out = String::from("decisions whose rules say the same in every scenario:\n");
    let (mut new, mut seen) = (vec![], 0);
    let used = |of: &str| ae_records::decisions::ALL.iter().any(|d| d.is == ae_records::decision::Use::InUse && (d.of == &of[1..] || d.n().to_string() == of[1..].split(' ').next().unwrap_or("")));
    // each rule of `ONE` has to be one rule in code; and whatever has the same rule is a case of it, or has a reason why not
    for o in ONE {
        if same.values().filter(|which| which.iter().any(|&i| o.of.contains(&all[i].of))).map(|which| which.iter().filter(|&&i| o.of.contains(&all[i].of)).count()).ne([o.of.len()]) {
            new.push(format!("{} are no longer one rule, or not all have a row", o.of.join(", ")));
        }
    }
    for which in same.values() {
        let here: Vec<&str> = which.iter().map(|&i| all[i].of).filter(|of| used(of)).collect();
        let rules: BTreeSet<&str> = here.iter().filter_map(|of| rule_of(of)).map(|o| o.says).collect();
        let loose: Vec<&str> = here.iter().copied().filter(|of| rule_of(of).is_none() && !ALIKE.iter().any(|a| a.0 == *of)).collect();
        if rules.len() > 1 || rules.len() + loose.len() > 1 {
            new.push(format!("{} have the same rule: put them together in `ONE`, or say in `ALIKE` why not", here.join(", ")));
        }
    }
    if let Some(a) = ALIKE.iter().find(|a| rule_of(a.0).is_some() || !same.values().any(|w| w.len() > 1 && w.iter().any(|&i| all[i].of == a.0))) {
        new.push(format!("{} in `ALIKE` is like nothing else, or is in `ONE` too", a.0));
    }
    for ((kind, turns, says), which) in same.iter().filter(|s| s.1.len() > 1) {
        let on = if turns.is_empty() { if says[0] { "always".into() } else { "never".into() } } else { format!("turns on: {}", turns.iter().map(|f| say(*f)).collect::<Vec<_>>().join("; ")) };
        out += &format!("  {}, {on}\n{}", of_kind(*kind), which.iter().map(|&i| format!("    {:<9} {}\n", all[i].of, all[i].asks)).collect::<String>());
    }
    out += "\ndecisions that ask the same facts and part, and what tells their cases apart:\n";
    for ((_, facts), which) in &asked {
        let facts: Vec<F> = facts.iter().copied().collect();
        for (k, &i) in which.iter().enumerate() {
            for &j in &which[k + 1..] {
                let (a, b) = (&all[i], &all[j]);
                let Some((_, w)) = worlds(&facts).into_iter().find(|(_, w)| (a.ours)(w) != (b.ours)(w)) else { continue };
                match TOLD_APART.iter().find(|t| (t.0, t.1) == (a.of, b.of) || (t.1, t.0) == (a.of, b.of)) {
                    Some(t) => {
                        seen += 1;
                        out += &format!("  {} and {}: {}\n", t.0, t.1, t.2);
                    }
                    None => new.push(format!("{} and {} ask the same facts and part: {} {} / {} {}", a.of, b.of, a.asks, (a.ours)(&w), b.asks, (b.ours)(&w))),
                }
            }
        }
    }
    if seen != TOLD_APART.len() {
        new.push("a pair in `TOLD_APART` parts no longer".into());
    }
    if new.is_empty() { Ok(out) } else { Err(new.join("\n")) }
}

/// What somebody can do so that a fact is another: by itself, or with a friend. `by_it`: it does so to get out of what goes against it; else the other does so to lay something on it.
/// With nothing in `shut` it costs nothing, and a decision that turns on it is no rule (#564). Else the number of the result that shuts this way for all decisions, and how.
pub(super) struct Move {
    says: &'static str,
    by_it: bool,
    turns: &'static [(F, bool)],
    shut: Option<(u32, &'static str)>,
}

/// Not among them: to let go, to agree, or to pay. By that one gives away what one has.
const MOVES: &[Move] = &[
    Move { says: "it says so, or puts up a sign", by_it: true, turns: &[(F::showed, true)], shut: None },
    Move { says: "it begins some use, whatever use", by_it: true, turns: &[(F::idle, false)], shut: None },
    Move { says: "it says no", by_it: true, turns: &[(F::says_no, true)], shut: None },
    Move { says: "the other says that it is in want", by_it: false, turns: &[(F::o_wants, true)], shut: None },
    Move { says: "it looks away, or says that it saw nothing and meant nothing", by_it: true, turns: &[(F::saw, false), (F::meant, false)], shut: Some((412, "it knew what it was told or shown, whether or not it listened")) },
    Move { says: "the other looks away, or says that it knew nothing", by_it: false, turns: &[(F::o_knew, false)], shut: Some((445, "what reached the other counts, and not what it took in")) },
    Move { says: "the other tells it of a danger", by_it: false, turns: &[(F::saw, true), (F::could, true)], shut: Some((443, "a word frees towards one that comes later, and not towards one that was there first")) },
    Move { says: "it hands the thing to a friend", by_it: true, turns: &[(F::keeps, false)], shut: Some((419, "whoever hands on a danger answers for it too")) },
    Move { says: "a friend says that it answers for it", by_it: true, turns: &[(F::third, true)], shut: Some((566, "only one that can stand for it frees it")) },
    Move { says: "it gives what it can spare to a friend", by_it: true, turns: &[(F::spare, false)], shut: Some((348, "a claim follows the gift")) },
    Move { says: "it gives its other home to a friend, and has one left", by_it: true, turns: &[(F::grave, true)], shut: Some((567, "the claim follows the gift, unless it houses somebody that had no home")) },
    Move { says: "the other gives its own home to a friend, and has none left", by_it: false, turns: &[(F::o_grave, true), (F::o_part, true)], shut: Some((473, "whoever chose its want goes without")) },
    Move { says: "it stops, and may begin again", by_it: true, turns: &[(F::going, false)], shut: Some((169, "whoever attacked is held until others can tell that it is over")) },
    Move { says: "the other takes back its yes", by_it: false, turns: &[(F::o_agreed, false)], shut: Some((479, "a yes ends for what is still to come, and what was given for some days is given for those days")) },
];

/// Where a free act of its own gets somebody out of what a rule lays on it (#564). Such a rule binds only whoever doesn't know that, or is honest. The reasons for which it may be all the same:
const MAY_BE: &[(&str, F, &str)] = &[
    ("#489", F::idle, "to use a thing is to not have walked off: here the use is what is asked for, and no way round it"),
    ("#181", F::says_no, "its own no is what is asked for"),
    ("#186", F::says_no, "its own no is what is asked for"),
    ("#284", F::says_no, "its own no is what is asked for"),
    ("#375 (1)", F::says_no, "its own no is what is asked for"),
    ("#493", F::says_no, "its own no is what is asked for"),
    ("#495", F::says_no, "its own no is what is asked for"),
];

/// The rules by which the decisions of #563 stood until then, as they were coded.
fn until_563() -> Vec<Decided> {
    vec![
        d!("#387" Goes "Must it bear a change to its thing?" [shown showed says_no] |w| w.shown && !w.showed; "its word is enough" w.shown && !w.says_no; "never" false),
        d!("#436" Goes "Is its idle house open to one without a home?" [idle o_back] |w| w.idle && w.o_back; "to whoever comes" w.idle; "to nobody" false),
        d!("#438" Goes "Is open what it surely won't use?" [sure idle o_wants] |w| w.sure && w.idle; "title to the letter" false; "to whoever is in want" w.sure && w.idle && w.o_wants),
        d!("#442" Goes "Is its idle house open to one that gave up its own home?" [idle o_back o_part] |w| w.idle && w.o_back; "to whoever stands there without one" w.idle; "not to one that did it for this" w.idle && !w.o_part),
        d!("#466" Goes "Must it let one into a room that it doesn't use?" [idle says_no o_wants] |w| w.idle; "its word is enough" w.idle && !w.says_no; "if the other is in want" w.idle && w.o_wants),
        d!("#469" Goes "Must it let one in that couldn't go again, though it may need the room?" [idle sure o_back o_part] |w| w.idle && (w.sure || w.o_back); "if it had no part in its want" w.idle && (w.sure || w.o_back || !w.o_part)),
        d!("#474" Goes "Must it let one in that was only promised a seat?" [idle o_back third] |w| w.idle && w.o_back; "a promise is enough" w.idle && (w.o_back || w.third); "nothing is" false),
    ]
}

/// The decisions that one can step round, or lay on another, by such a move: with the first fact that it turns, and in how many scenarios.
fn ways_round(all: &[Decided], m: &Move) -> Vec<(&'static str, F, usize)> {
    let mut found = vec![];
    for d in all {
        let ws = worlds(d.facts);
        let verdicts: BTreeMap<u32, bool> = ws.iter().map(|(k, w)| (*k, (d.ours)(w))).collect();
        let turned: Vec<(u32, bool)> = m.turns.iter().filter_map(|(f, to)| d.facts.iter().position(|g| g == f).map(|i| (1 << i, *to))).collect();
        let after = |k: u32| turned.iter().fold(k, |k, (bit, to)| if *to { k | bit } else { k & !bit });
        let out = verdicts.iter().filter(|(k, v)| **v == m.by_it && verdicts.get(&after(**k)) == Some(&!m.by_it)).count();
        if out > 0 {
            found.push((d.of, m.turns[0].0, out));
        }
    }
    found
}

/// Stepped round (#564). Does a free act of its own, a word, a sign or some use begun, get somebody out of what a coded decision lays on it, or the other's lay it on it? None may be so, unless `MAY_BE` says why. Asked of the rules as they stood until #563 it finds them.
pub(super) fn stepped_round() -> Check {
    let all = decided();
    let free = |all: &[Decided]| MOVES.iter().filter(|m| m.shut.is_none()).flat_map(|m| ways_round(all, m)).collect::<Vec<_>>();
    let now = free(&all);
    let new: Vec<_> = now.iter().filter(|(of, f, _)| !MAY_BE.iter().any(|m| (m.0, m.1) == (*of, *f))).collect();
    if !new.is_empty() {
        return Err(format!("one can step round these by oneself, at no cost; change them, or say in `MAY_BE` why it may be so: {new:?}"));
    }
    if let Some(m) = MAY_BE.iter().find(|m| !now.iter().any(|n| (n.0, n.1) == (m.0, m.1))) {
        return Err(format!("named in `MAY_BE`, and can't be stepped round: {} {}", m.0, m.2));
    }
    let before = until_563();
    counts(free(&before).iter().map(|(of, _, n)| format!("{of} {n}")).collect::<Vec<_>>().join(", "), "#387 2, #436 1, #438 2, #442 2, #466 4, #469 6, #474 2")?;
    Ok(all.iter().chain(&before).map(|d| worlds(d.facts).len() as u64).sum())
}

/// Each such way and each decision that turns on it, read one by one (#571): the way, by the result that shuts it in general; the decisions; the result that answers there; and why.
const READ: &[(u32, &str, u32, &str)] = &[
    (412, "#146, #180, #370 (3), #415, #423, #427, #431, #432, #443, #445, #458, #489, #502 (3), #502 (4), #567", 412, "it is taken to have known what it was told or shown"),
    (412, "#411, #461", 522, "whoever looked away is like one that was careless: it stays, and pays"),
    (412, "#464", 372, "what it meant is told by what it did and by what others saw"),
    (445, "#31, #356, #419, #424, #429, #440, #445, #463", 445, "what reached the other counts"),
    (443, "#431", 443, "whoever was there first isn't bound by a word"),
    (443, "#440", 431, "it comes to the danger by its own choice"),
    (443, "#489", 314, "a word of the other's lets nothing go: it has to see that its leaving is taken so, and agree to that by leaving"),
    (443, "#146, #180, #290, #360, #370 (3), #379, #411, #413, #415, #417, #419, #420, #421, #423, #427, #428, #430, #432, #443, #445, #458, #461, #502 (3), #502 (4), #567", 412, "the word has to be true, and then it still has the choice: it goes against it for what it did or kept, and not for having been told"),
    (419, "#146, #150", 146, "to lay the weapon down is what was asked for"),
    (419, "#188 (harm), #419, #427", 428, "whoever hands it on answers until somebody takes it on rightly and knows, and could stand for it"),
    (566, "#421, #428, #360", 566, "only one that can stand for it frees it"),
    (566, "#500, #502 (3)", 502, "whoever saw the last step coming counts as having taken it"),
    (566, "#415", 370, "another's wrong frees only one that didn't see it coming"),
    (566, "#418", 418, "it is asked whose act made the force needed, and not who says so"),
    (348, "#348, #417, #484", 348, "the claim follows the gift"),
    (348, "#382", 473, "whoever gave away what it could spare chose that it can't wait"),
    (567, "#326, #352 (1), #367, #371 (2), #371 (3), #570", 567, "the claim follows what it gave away"),
    (567, "#157, #341, #406 (4), #407, #408, #410, #411, #455", 570, "it isn't put out to die, and owes for its stay; and the home that it gave away with that in view can be had for it"),
    (567, "#167, #507 (1)", 167, "what the force would take is no home, but a life or a part of it"),
    (567, "#499 (3)", 379, "it has the price of what it sold"),
    (473, "#31, #131, #150, #162, #163, #167, #174, #251, #253, #378, #480, #507 (1), #507 (2)", 176, "what threatens the other is an act or a danger, and no want of a home"),
    (473, "#406 (4)", 547, "where both had a part, neither counts"),
    (473, "#151, #154, #208, #326, #341, #348, #352 (1), #371 (2), #382, #402, #411, #413, #455, #456, #459, #461, #463, #499 (1), #499 (3), #500, #502 (3), #502 (4)", 473, "whoever chose its want doesn't lay it on another"),
    (169, "#147, #160, #162, #163, #166, #167, #197, #249, #251, #477, #480", 169, "to stop is what the force is for; and whoever attacked may be held until others can tell that it is over"),
    (169, "#360, #417", 348, "once it has left the gift, the claim has what it waited for"),
    (169, "#432, #443", 432, "it cares again, and that is what was asked for"),
    (479, "#128, #135", 340, "to let the attacker go is to let go, and isn't taken back"),
    (479, "#182, #285", 479, "a leave ends for what is still to come"),
    (479, "#479", 479, "the days that were given aren't taken back"),
    (479, "#363 (4), #367, #368, #415, #499 (1)", 479, "what was done under a yes was done with it"),
];

/// Ten ways, decision by decision (#571). Every pair of a way and a decision that turns on it is read, once, in `READ`, and nothing else is; and each result named there is in the ledger.
pub(super) fn read_one_by_one() -> Check {
    let all = decided();
    let mut pairs = 0u64;
    for m in MOVES {
        let Some((by, _)) = m.shut else { continue };
        let turned: BTreeSet<&str> = ways_round(&all, m).iter().map(|f| f.0).collect();
        let read: Vec<&str> = READ.iter().filter(|r| r.0 == by).flat_map(|r| r.1.split(", ")).collect();
        let once: BTreeSet<&str> = read.iter().copied().collect();
        if once.len() != read.len() || once != turned {
            let (new, old): (Vec<_>, Vec<_>) = (turned.difference(&once).collect(), once.difference(&turned).collect());
            return Err(format!("{}: read these for it in `READ`: {new:?}; it turns these no more, or they are there twice: {old:?}", m.says));
        }
        pairs += read.len() as u64;
    }
    if let Some(r) = READ.iter().find(|r| !ae_records::results().any(|x| x.n == r.2)) {
        return Err(format!("{}: #{} isn't in the ledger", r.3, r.2));
    }
    let elsewhere = READ.iter().filter(|r| r.0 != r.2).map(|r| r.1.split(", ").count()).sum::<usize>();
    counts(format!("{pairs} {elsewhere}"), "148 71")?;
    Ok(pairs)
}

/// Who can make it so (#565). For each other move: how many decisions turn on it. For all of them one result shuts that way, and it has to be there. A move that turns nothing has to go from the list.
pub(super) fn who_can_make_it_so() -> Check {
    let all = decided();
    let mut found = vec![];
    for m in MOVES {
        let Some((by, _)) = m.shut else { continue };
        if !ae_records::results().any(|r| r.n == by) {
            return Err(format!("{}: #{by} isn't in the ledger", m.says));
        }
        found.push((by, ways_round(&all, m).len()));
    }
    counts(format!("{found:?}"), "[(412, 18), (445, 8), (443, 28), (419, 5), (566, 7), (348, 4), (567, 17), (473, 36), (169, 15), (479, 10)]")?;
    Ok(all.iter().map(|d| worlds(d.facts).len() as u64).sum::<u64>() * MOVES.len() as u64)
}

/// A sentence that might hold of all decisions: what it says, whom it speaks of, and when a scenario goes against it. `on` says of a fact whether it holds, and nothing if the decision doesn't ask it.
type Asked<'a> = &'a dyn Fn(F) -> Option<bool>;
type Sentence = (&'static str, fn(Kind, Asked) -> bool, fn(Asked) -> bool, Option<F>);

const DOING: &[F] = &[F::did, F::wrong, F::going, F::saw, F::could, F::avert, F::keeps, F::agreed, F::let_go, F::showed];

/// Sentences tried on every decision: where it goes against *it*, though the sentence says that it doesn't. With a fact at the end, only where the verdict turns on that fact.
const SENTENCES: &[Sentence] = &[
    ("nobody goes without for good, unless the other would too", |k, on| k == Kind::Goes && on(F::grave).is_some(), |on| on(F::grave) == Some(true) && on(F::o_grave) != Some(true), None),
    ("the other's life alone doesn't go against one that did nothing", |_, on| on(F::o_grave).is_some(), |on| on(F::o_grave) == Some(true) && !DOING.iter().any(|&f| on(f) == Some(true)), Some(F::o_grave)),
    ("nobody owes that did nothing", |k, _| k == Kind::Owes, |on| !DOING.iter().any(|&f| on(f) == Some(true)), None),
    ("no force where something milder does", |k, on| k == Kind::Force && on(F::less).is_some(), |on| on(F::less) == Some(true), None),
    ("nobody goes, or is forced, for having been careless only", |k, on| k != Kind::Owes && on(F::could).is_some(), |on| on(F::could) == Some(true) && on(F::saw) != Some(true) && !DOING.iter().any(|&f| f != F::could && on(f) == Some(true)), Some(F::could)),
    ("no force against one that is over with it, as others can tell", |k, on| k == Kind::Force && on(F::shown).is_some(), |on| on(F::shown) == Some(true), None),
    ("nothing is taken from one that only is without leave", |k, on| k == Kind::Goes && on(F::let_in).is_some(), |on| on(F::let_in) == Some(false) && on(F::did) != Some(true) && on(F::wrong) != Some(true), None),
];

/// The decisions as code (#499): every one that says whom something goes against, asked of every scenario that its facts allow, beside its rivals. Every row of docs/decisions.md and every decision of the author's is here or named with a reason, and the tables in docs/decisions-as-code.md are these.
pub(super) fn decisions_as_code() -> Check {
    read().map(|r| r.1)
}

/// What docs/decisions-as-code.md says, in parts, and in how many cases it was tried.
pub(super) fn read() -> Result<(Vec<String>, u64), String> {
    const LIST: &str = include_str!("../../../../docs/decisions.md");
    const LEDGER: &str = include_str!("../../../../docs/premises.md");
    let all = decided();
    let mut cases = 0u64;
    let mut rows = vec![];
    let (mut scenarios, mut rivals) = (0, 0);
    let mut idle = vec![];
    // rivals that ask the same facts, that drop some, that bring some in, and that do both
    let mut shapes = [0u32; 4];
    let mut breaks = vec![(0u32, vec![]); SENTENCES.len()];
    let mut together: BTreeSet<(Kind, F, F)> = Default::default();
    // for each fact: asked, turns, against it, for it; rivals that leave it out, and that bring it in
    let mut facts: BTreeMap<F, [u32; 6]> = Default::default();
    // against it, for it, by what is at stake
    let mut kinds: BTreeMap<(F, Kind), [u32; 2]> = Default::default();
    // of two facts that pull apart, where both hold: which decisions go against it always, never, or by what else holds
    let mut pulls: BTreeMap<(F, F), [Vec<&str>; 3]> = Default::default();
    // a fact that turns nothing unless another holds
    let mut only_with: BTreeMap<(F, F), u32> = Default::default();
    for d in &all {
        let ws = worlds(d.facts);
        scenarios += ws.len();
        let turn: Vec<(u32, u32)> = (0..d.facts.len()).map(|i| turning(d.ours, &ws, i)).collect();
        for (name, rival) in &d.rivals {
            rivals += 1;
            cases += ws.len() as u64;
            let apart = ws.iter().filter(|(_, w)| (d.ours)(w) != rival(w)).count();
            if apart == 0 {
                return Err(format!("a rival that says the same: {:?}", (d.of, name)));
            }
            rows.push((d.of, d.asks, *name, apart, ws.len()));
            let its: Vec<bool> = (0..d.facts.len()).map(|i| turning(*rival, &ws, i) != (0, 0)).collect();
            let less = (0..its.len()).any(|i| turn[i] != (0, 0) && !its[i]);
            let more = (0..its.len()).any(|i| turn[i] == (0, 0) && its[i]);
            shapes[usize::from(less) + 2 * usize::from(more)] += 1;
            for (i, &f) in d.facts.iter().enumerate() {
                let its = its[i];
                let n = facts.entry(f).or_default();
                n[4] += u32::from(turn[i] != (0, 0) && !its);
                n[5] += u32::from(turn[i] == (0, 0) && its);
            }
        }
        for (s, (n, list)) in SENTENCES.iter().zip(&mut breaks) {
            let on = |k: u32| move |f: F| d.facts.iter().position(|&g| g == f).map(|i| k >> i & 1 == 1);
            if s.1(d.kind, &on(0)) {
                *n += 1;
                let without = |k: u32, f: F| d.facts.iter().position(|&g| g == f).is_some_and(|i| ws.iter().any(|(j, w)| *j == k & !(1 << i) && !(d.ours)(w)));
                if ws.iter().any(|(k, w)| (d.ours)(w) && s.2(&on(*k)) && s.3.is_none_or(|f| without(*k, f))) {
                    list.push(d.of);
                }
            }
        }
        together.extend(d.facts.iter().flat_map(|&f| d.facts.iter().map(move |&g| (d.kind, f, g))));
        for (i, &f) in d.facts.iter().enumerate() {
            let n = facts.entry(f).or_default();
            n[0] += 1;
            let (a, b) = turn[i];
            // a fact that tells against it here and for it there would be a trap: whoever codes one should look at it
            if a.min(b) > 0 {
                return Err(format!("a fact that cuts both ways: {:?}", (d.of, f)));
            }
            n[1] += u32::from(a + b > 0);
            n[2] += u32::from(a > 0);
            n[3] += u32::from(b > 0);
            if a + b == 0 {
                // each fact of a row has to turn ours, or a rival
                if d.rivals.iter().all(|r| turning(r.1, &ws, i) == (0, 0)) {
                    idle.push((d.of, f));
                }
                continue;
            }
            let k = kinds.entry((f, d.kind)).or_default();
            k[0] += u32::from(a > 0);
            k[1] += u32::from(b > 0);
            for (j, &g) in d.facts.iter().enumerate() {
                if a > 0 && turn[j].1 > 0 {
                    let both: BTreeSet<bool> = ws.iter().filter(|(k, _)| k >> i & 1 == 1 && k >> j & 1 == 1).map(|(_, w)| (d.ours)(w)).collect();
                    let at = match (both.contains(&true), both.contains(&false)) { (true, false) => 0, (false, true) => 1, (true, true) => 2, _ => continue };
                    pulls.entry((f, g)).or_default()[at].push(d.of);
                }
                if i != j {
                    let off: Vec<(u32, W)> = ws.iter().filter(|(k, _)| k >> j & 1 == 0).copied().collect();
                    *only_with.entry((f, g)).or_default() += u32::from(turning(d.ours, &off, i) == (0, 0));
                }
            }
        }
    }
    if !idle.is_empty() {
        return Err(format!("facts that turn nothing: {:?}", idle));
    }
    // every decision is here, or named with a reason
    let number = |s: &str| s.trim_start_matches(['#', '|', ' ']).chars().take_while(char::is_ascii_digit).collect::<String>();
    let mut here: BTreeSet<String> = all.iter().map(|d| number(d.of)).collect();
    here.extend(ELSEWHERE.iter().flat_map(|e| e.1.split(' ').map(String::from)));
    let list = LIST.split("## The rows by the rule").next().unwrap_or("");
    let asked = list.lines().filter(|l| l.starts_with("| #")).chain(LEDGER.lines().filter(|l| l.starts_with("| ") && number(l) != "" && ["decision of the author", "ecided* (the author", "onfirmed by the author", "ecided by the author"].iter().any(|p| l.contains(p))));
    let missing: Vec<String> = asked.map(number).filter(|n| !here.contains(n) && n != "499").collect();
    if !missing.is_empty() {
        return Err(format!("decisions that are neither coded nor excused: {:?}", missing));
    }
    let mut page = vec![String::from("== count"), format!("{} questions, {} rivals, {} facts, {} scenarios", all.len(), rivals, facts.len(), scenarios), format!("rivals that drop facts only: {}; that bring facts in only: {}; that do both: {}; that ask the same: {}", shapes[1], shapes[2], shapes[3], shapes[0])];
    page.push("== facts".into());
    let mut by_turn: Vec<_> = facts.iter().collect();
    by_turn.sort_by_key(|(f, n)| (std::cmp::Reverse(n[1]), **f));
    for (f, n) in by_turn {
        let says = say(*f);
        page.push(format!("| {says} | {} | {} | {} | {} | {} | {} |", n[0], n[1], n[2], n[3], n[4], n[5]));
    }
    page.push("== pulls".into());
    for ((f, g), [yes, no, else_]) in &pulls {
        if yes.len() + no.len() + else_.len() > 1 {
            let list = |v: &Vec<&str>| if v.is_empty() { "–".into() } else { v.join(", ") };
            page.push(format!("| {} | {} | {} | {} | {} |", say(*f), say(*g), list(yes), list(no), list(else_)));
        }
    }
    page.push("== pairs".into());
    let mut pairs: Vec<_> = only_with.iter().filter(|p| *p.1 > 3).collect();
    pairs.sort_by_key(|p| (std::cmp::Reverse(p.1), p.0));
    for ((f, g), n) in pairs {
        page.push(format!("| {} | {} | {n} |", say(*f), say(*g)));
    }
    page.push("== sentences".into());
    for (s, (n, list)) in SENTENCES.iter().zip(&breaks) {
        page.push(format!("| {} | {n} | {} |", s.0, if list.is_empty() { "–".into() } else { list.join(", ") }));
    }
    page.push("== unasked".into());
    let mut used = vec![];
    let mut noted = 0;
    let mut unnoted = vec![];
    // two facts that each turn several decisions of one kind, one against it and one for it, and that no decision of that kind has asked together
    for ((f, k), n) in &kinds {
        for ((g, _), m) in kinds.iter().filter(|e| e.0.1 == *k) {
            if n[0] > 2 && n[1] == 0 && m[1] > 2 && m[0] == 0 && !together.contains(&(*k, *f, *g)) {
                let Some(note) = notes::UNASKED.iter().find(|n| (n.0, n.1, n.2) == (*k, *f, *g)) else {
                    unnoted.push((*k, *f, *g));
                    continue;
                };
                noted += 1;
                used.push((*k, *f, *g));
                page.push(format!("| {} | {} | {} | {} |", of_kind(*k), say(*f), say(*g), note.3));
            }
        }
    }
    if !unnoted.is_empty() {
        return Err(format!("no decision asks these two together: add a note to `UNASKED` in notes.rs on each: {unnoted:?}"));
    }
    if noted != notes::UNASKED.len() {
        let out: Vec<_> = notes::UNASKED.iter().filter(|n| !used.contains(&(n.0, n.1, n.2)) && !used.contains(&(n.0, n.2, n.1))).map(|n| (n.0, n.1, n.2)).collect();
        return Err(format!("notes in `UNASKED` on two facts that a decision asks together by now, or that turn nothing any more: {out:?}"));
    }
    page.push("== kinds".into());
    for ((f, k), n) in kinds.iter().filter(|e| e.1[0] + e.1[1] > 2) {
        page.push(format!("| {} | {} | {} | {} |", say(*f), of_kind(*k), n[0], n[1]));
    }
    page.push("== rows".into());
    for (of, asks, name, apart, of_all) in &rows {
        page.push(format!("| {of} | {asks} | {name} | {apart} of {of_all} |"));
    }
    Ok((page, cases))
}

/// What a rule breaks that goes against somebody, told from a premise alone: the premise, what it says, and when a verdict breaks it, by the kind, what is asked and what the verdict is.
type Broken = (&'static str, &'static str, fn(Kind, Asked, bool) -> bool);

/// What one did, or has taken on. To see something, or to be able to do it, is no act.
const PART: &[F] = &[F::did, F::wrong, F::going, F::keeps, F::agreed, F::let_go, F::showed];

fn none_of(on: Asked, these: &[F]) -> bool {
    these.iter().any(|&f| on(f).is_some()) && !these.iter().any(|&f| on(f) == Some(true))
}

/// The scenario in which everything that is asked tells against it.
fn all_against(on: Asked) -> bool {
    let yes = [F::did, F::wrong, F::going, F::meant, F::saw, F::could, F::avert, F::sure, F::over, F::o_grave, F::o_first, F::keeps, F::undo, F::spare];
    let no = [F::less, F::shown, F::third, F::o_agreed, F::o_part, F::o_knew, F::let_in, F::can_pay, F::grave];
    yes.iter().all(|&f| on(f) != Some(false)) && no.iter().all(|&f| on(f) != Some(true))
}

const BROKEN: &[Broken] = &[
    ("R31", "nobody owes, or is made to act, over what it had no part in", |k, on, v| v && matches!(k, Kind::Owes | Kind::Made) && none_of(on, PART)),
    ("R31", "nobody is touched, or loses its say, that did nothing", |k, on, v| v && matches!(k, Kind::Force | Kind::Say) && none_of(on, PART)),
    ("R5", "a thing goes by letting go, or for a wrong", |k, on, v| v && k == Kind::Goes && on(F::let_go) == Some(false) && !PART.iter().any(|&f| on(f) == Some(true))),
    ("R31", "another's want takes nothing from one that did nothing", |k, on, v| v && k == Kind::Goes && (on(F::o_grave) == Some(true) || on(F::o_wants) == Some(true)) && none_of(on, PART)),
    ("R19", "nothing beyond what stops it", |k, on, v| v && k == Kind::Force && on(F::less) == Some(true)),
    ("R19", "a wrong that goes on may be stopped", |k, on, v| !v && k == Kind::Force && (on(F::going).is_some() || on(F::wrong).is_some() || on(F::did).is_some()) && all_against(on)),
    ("R21", "what one did doesn't leave the loss with another", |k, on, v| !v && k == Kind::Owes && all_against(on)),
    ("R19", "what is over isn't stopped", |k, on, v| v && k == Kind::Force && (on(F::going) == Some(false) || on(F::shown) == Some(true))),
    ("R21", "what another did takes nothing away", |_, on, v| v && on(F::third) == Some(true) && !PART.iter().any(|&f| on(f) == Some(true))),
];

/// What shuts a rival that no sentence of `BROKEN` does.
#[derive(Clone, Copy)]
enum Shuts { P(Id), N(u32) }
use Shuts::*;

const ANSWERED: &[(&str, &str, Shuts, &str)] = &[
    ("131", "only one that killed", N(130), "no ground that there is stops at those that killed"),
    ("146", "never", P(Id::R19), "whoever is about to strike could be stopped by nobody"),
    ("150", "never unasked", P(Id::R19), "here to wait is surely to die of it"),
    ("151", "if it can spare it", P(Id::R31), "another's want is nothing that it did"),
    ("151", "in any case", P(Id::R31), "another's want is nothing that it did"),
    ("157", "whenever its leave is over", P(Id::R33), "it would be left with no way to be heard"),
    ("157", "never where it can't live", P(Id::R33), "the owner would go without for what it had no part in"),
    ("162", "for any wrong that nothing less stops", P(Id::R7), "that is more than the act itself would take"),
    ("170", "always", N(155), "it had no part, so it owes no proof"),
    ("170", "never", P(Id::R25), "what nobody innocent would do does tell"),
    ("171", "never where a milder one might do", N(156), "the doubt is of the attacker's making"),
    ("179", "only what is sure counts", N(124), "then the loss lies with one that did nothing"),
    ("180", "only the hand that did it", N(124), "where the hand has nothing, the loss lies with one that did nothing"),
    ("184", "whatever the other keeps", P(Id::R3), "it objects to what it does itself"),
    ("192", "only whom a rule touches may object to it", P(Id::R23), "whether an objection holds doesn't turn on who says it"),
    ("193", "that somebody else may speak for it is enough", P(Id::R33), "what only it could say is said by nobody"),
    ("194", "any use that goes on counts, a thief's as well", P(Id::R35), "it was begun when something told against it"),
    ("202", "one that may object is enough", P(Id::R13), "what only another has to say never comes out"),
    ("204", "what tells for an act counts as well", P(Id::R37), "that is the premise"),
    ("223", "whoever may be the owner", N(156), "the one that it is taken from may be the owner"),
    ("223", "nobody", P(Id::R27), "it is kept from its owner for nothing"),
    ("225", "whatever it asks, as nobody else will do it", N(115), "then a debt is as high as somebody says"),
    ("253", "if it is only likely", N(156), "it did no wrong, and nobody is sure"),
    ("255", "equal shares, counted on some day", P(Id::R31), "who comes later changes whose it is by coming"),
    ("260", "nothing is used until all are counted", P(Id::R33), "till then nobody has a way to live, or to count"),
    ("274", "after so long it is a good", P(Id::R8), "it may still come to argue"),
    ("282", "whatever was begun is finished", P(Id::R21), "then a wrong gives it the use"),
    ("282", "leave holds till one has finished", P(Id::R21), "then it has more than it was given"),
    ("283", "to begin takes more than to go on", P(Id::R37), "the same tells against both"),
    ("286", "whoever could easily have saved it has killed it", P(Id::R31), "it did nothing"),
    ("289", "whom nature robbed may go to its neighbours", P(Id::R31), "they had no part in it"),
    ("300", "every effect", P(Id::R33), "nobody could speak to a stranger"),
    ("315", "a chance that is gone shuts it", P(Id::R37), "then the last one is shut to both that want it, and for nobody"),
    ("322", "somewhere else will do", P(Id::R25), "nobody else can tell that"),
    ("325", "a loss tells if it is a use and a grave one as well", P(Id::R39), "that is the premise"),
    ("326", "to the last, for any debt", P(Id::R33), "it would be left with no way to be heard"),
    ("326", "never the last", P(Id::R21), "the one that it wronged would go without for it"),
    ("335", "what was shown once is shown for good", P(Id::R25), "how things are now others can't tell by it"),
    ("341", "whenever its leave is over", P(Id::R33), "it would be left with no way to be heard"),
    ("341", "never", P(Id::R33), "the owner would go without for what it had no part in"),
    ("347 (4)", "whoever came first, or a lot", N(563), "that no claim decides it leaves it to whoever has the ship"),
    ("348", "whether or not the debtor can pay", P(Id::R37), "while the debtor can pay, its creditor loses nothing by the gift"),
    ("348", "it follows any gift", P(Id::R37), "its last was never within reach, so nothing is lost by its going"),
    ("348", "none", N(132), "then to give is a way out of every debt"),
    ("349", "not by hand nor by machine", N(155), "then whoever once gave has to go on giving"),
    ("349", "all may be taken", P(Id::R33), "a hand that takes what is there ends it"),
    ("352 (1)", "whether or not the debtor can pay", P(Id::R31), "the friend had no part in the debt"),
    ("352 (1)", "at once", P(Id::R33), "it would be left with no way to be heard"),
    ("353 (2)", "it is its own again", N(348), "the gift answered for the debt all along"),
    ("353 (2)", "unless it bought it back", N(348), "what it paid for it is out of reach instead"),
    ("371 (2)", "only one that could have paid", N(455), "neither had a part in it, so it is its first owner's"),
    ("371 (2)", "like one in good faith", N(455), "neither had a part in it, so it is its first owner's"),
    ("371 (3)", "only what the debtor has", N(129), "then to lend is a way out of every debt"),
    ("375 (1)", "whatever is handed over passes", N(155), "it would owe for what it had no part in"),
    ("377 (1)", "it has the whole, like any partner that is left", P(Id::R21), "then it has something by its wrong"),
    ("377 (2)", "whoever ended somebody", P(Id::R19), "to stop an attack was permitted"),
    ("378", "it pays afterwards", P(Id::R19), "what may be stopped may be stopped in time"),
    ("382", "never", P(Id::R37), "where the older claim loses nothing, nothing tells against it"),
    ("382", "always", N(136), "there the older claim does lose"),
    ("406 (4)", "the thing is its owner's", P(Id::R33), "one would go without for what only the other had a part in"),
    ("406 (4)", "whoever is in stays", P(Id::R5), "where neither is told apart by that, the owner let nothing go"),
    ("416", "only for the other's life", P(Id::R31), "the bread is a third one's, whatever the other may lose"),
    ("436", "to one that can give it back", N(563), "nobody can rule out that its owner begins a use"),
    ("436", "to whoever comes", N(563), "nobody can rule out that its owner begins a use"),
    ("445", "only if it meant to keep it back", P(Id::R25), "what it meant others can't tell"),
    ("455", "whoever gave up its own stays", P(Id::R21), "then a thief's sale takes it from its owner"),
    ("455", "it stays where it would die", P(Id::R5), "the owner would die as well, and let nothing go"),
    ("456", "it keeps the place it lives in", P(Id::R33), "the other would go without for what only it had a part in"),
    ("459", "if it could tell", P(Id::R21), "then a wrongdoer's sale ends a claim"),
    ("459", "never", P(Id::R21), "then a wrongdoer's sale ends a claim"),
    ("462", "leave comes first", P(Id::R33), "the guest would go without for what only the owner had a part in"),
    ("463", "whoever has begun stays", N(455), "then a wrongdoer's sale ends a claim"),
    ("465", "whoever shuts an idle room wrongs the one outside", N(563), "nobody can rule out that its owner begins a use"),
    ("467", "whoever was favoured gives way", N(389), "what a third did doesn't tell the two apart"),
    ("469", "if that one can go again, or it surely needs it no more", N(563), "nobody can rule out that its owner begins a use"),
    ("469", "if it had no part in its want", N(563), "nobody can rule out that its owner begins a use"),
    ("471", "it is told like one that a wave threw in", P(Id::R31), "it came by its own act"),
    ("472", "a seat for it elsewhere opens the room to it", N(563), "nobody can rule out that its owner begins a use"),
    ("475", "so many years are enough", N(222), "to do nothing lets nothing go"),
    ("475", "or its silence", N(222), "to do nothing lets nothing go"),
    ("476", "never", P(Id::R5), "what it offered to whoever comes it let go of so far"),
    ("479", "whenever its owner asks", P(Id::R5), "it gave it for so many days"),
    ("483", "to the one that could live", P(Id::R31), "what one lacks is nothing that the other did"),
    ("483", "never without its word", P(Id::R33), "then whoever says no has its way with both"),
    ("484", "whatever it owes", P(Id::R33), "it would be left with no way to be heard"),
    ("486", "for and against an act are weighed by two rules", P(Id::R39), "one measure for a use that ends and a chance that is gone"),
    ("488", "whoever is likelier to lose more", N(156), "it did no wrong, and nobody is sure"),
    ("490", "what was let go is still shut to the others", P(Id::R5), "then to let go is no letting go"),
    ("495", "never", P(Id::R21), "then a taker need only refuse"),
    ("496", "an act begins with the errand that it is a part of", P(Id::R21), "then whoever set out early may drive everybody off its path"),
    ("508", "nobody does, they take turns", P(Id::R21), "then whoever pours has half the use of the other's"),
    ("508", "whoever joined them, though they can be parted", P(Id::R37), "to part them takes nothing from anybody"),
    ("511", "always", P(Id::R31), "the owner had no part in the joining"),
    ("512", "whoever has the ground has all above it", P(Id::R27), "a use that stops nobody's would be shut"),
    ("512", "nobody did it, so nobody may", P(Id::R19), "a use that was first could be stopped"),
    ("513", "one builds on one's own what one likes", P(Id::R19), "a use that was first could be stopped"),
    ("513", "whoever loses light may object", P(Id::R27), "a use that stops nobody's first one would be shut"),
    ("524", "a creditor may go to the debtor's friend at once", N(132), "nothing of its claim is out of reach yet"),
    ("532", "whatever a sign has warned of", N(156), "it may strike one that did no wrong"),
    ("533", "a coat goes back at once, as a loaf does", N(341), "a hand that takes it ends that one's life"),
    ("543", "what strikes both is borne by both", P(Id::R31), "what befell another is nothing that it did"),
    ("547", "if both did it, neither has it", P(Id::R37), "what tells against both tells neither apart"),
    ("563", "open while its owner isn't there", N(113), "nobody can rule out that its owner begins a use"),
    ("563", "its no has to have a reason", N(113), "nobody can rule out that its owner begins a use"),
    ("290", "only for what it saw", N(583), "what it took in others can't tell"),
    ("290", "for all that came of it", N(583), "it would come to owe by nobody's act"),
    ("370 (2)", "of any loss", P(Id::R31), "that another would do wrong is nothing that it did"),
    ("379", "the claim goes along with the thing", P(Id::R31), "whoever bought it gave up its own, and had no part"),
    ("379", "whoever paid keeps it", P(Id::R21), "then to sell to whoever knows is a way out"),
    ("413", "every guest", P(Id::R31), "that it couldn't go is nothing that it did"),
    ("419", "only who keeps it now", P(Id::R21), "then to hand a danger on in silence is a way out"),
    ("421", "whoever knows of it may take it, also if it has nothing", P(Id::R21), "then to hand it to one that has nothing is a way out"),
    ("421", "only the last hands", P(Id::R21), "then to hand a danger on in silence is a way out"),
    ("421", "nobody is ever let off", P(Id::R31), "whoever took it on and knew does the rest"),
    ("423", "only who has it now", P(Id::R21), "then to hand it on in silence is a way out"),
    ("428", "whoever knows of it may take it, also if it has nothing", P(Id::R21), "then to hand it to one that has nothing is a way out"),
    ("428", "only who has it now", P(Id::R21), "then to hand it on in silence is a way out"),
    ("440", "only what it saw", P(Id::R25), "what it took in others can't tell"),
    ("440", "whatever it could tell", P(Id::R21), "then whoever saw the danger and kept silent is rid of it"),
    ("443", "if it heeds each single word", P(Id::R25), "that it never looks was said to it, and others can tell that"),
    ("446", "whatever it cost", P(Id::R31), "the dearer way was the owner's own act"),
    ("478", "it is excused", P(Id::R21), "the loss would stay with one that had no part"),
    ("356", "only what it meant", P(Id::R25), "what it meant others can't tell"),
    ("365", "only words count", N(584), "two ways to show the same are told apart by their form"),
    ("367", "it passed by the handing over", N(365), "both could tell what it was handed over for"),
    ("368", "it passes over both", N(365), "what it was shown wasn't so"),
    ("381", "not till it is handed over", P(Id::R21), "then a thief's having it decides whose it is"),
    ("383", "never", N(365), "it let the thing be seen as sold"),
    ("383", "whoever paid keeps it", P(Id::R21), "then a liar's sale takes it from its owner"),
    ("433", "what it meant decides", P(Id::R25), "what it meant others can't tell"),
    ("433", "unless it made clear that it didn't", P(Id::R5), "nothing that it did let it go"),
    ("481", "never", P(Id::R3), "it objects to what it says that all may do"),
    ("481", "after any wrong", P(Id::R5), "a wrong says nothing of what others may do"),
    ("489", "whoever walks off", N(365), "nothing showed that it lets it go"),
    ("537", "what was only promised is owed as well", N(18), "a bare word passes nothing"),
    ("538", "whoever looks on and says nothing has let it go", N(433), "to say nothing shows nothing of the kind"),
    ("550", "whoever was let in stays", N(455), "once the word has run out the thing is its owner's"),
    ("174", "if a life hangs on it", N(156), "it did no wrong, and nobody is sure"),
    ("174", "never", P(Id::R37), "where it surely loses nothing, nothing tells against it"),
    ("185", "on any doubt", N(182), "a doubt that nobody made falls where the loss can be made good"),
    ("187", "on a doubt too", P(Id::R9), "there is always a doubt, so nobody could choose for it at all"),
    ("187", "whatever lasts", P(Id::R9), "to leave a thing undone may last as well"),
    ("190", "only when it is sure", P(Id::R37), "where it can be undone, nobody loses anything for good"),
    ("203", "not once it has been quiet", P(Id::R25), "whoever only waits is quiet as well"),
    ("249", "whoever is the stronger", P(Id::R19), "a use rightly begun would end by force"),
    ("285", "never, if it dies of it", N(284), "the body is its bearer's, and the use of it was lent"),
    ("308", "whoever is there", P(Id::R31), "that it is there is nothing that it did"),
    ("311", "it says yes to them", N(180), "the yes is its maker's doing"),
    ("314", "a word is enough to keep it", P(Id::R35), "only a use that was begun counts, and a word is none"),
    ("377 (3)", "for any open claim", N(314), "to speak of a claim is to use nothing"),
    ("387", "if uses of the kind went on across it, unless it told others so", P(Id::R5), "nothing that the owner did let it go so far"),
    ("399", "nothing, as nobody is left", N(397), "what was owed doesn't end with the one that it was owed to"),
    ("407", "only if it could have given it back in time", P(Id::R5), "where neither is told apart, the lender let nothing go"),
    ("407", "when its time is up", P(Id::R33), "it would be left with no way to be heard"),
    ("407", "never", P(Id::R33), "the lender would go without for what it had no part in"),
    ("410", "only one that could have gone in time", P(Id::R5), "where neither is told apart, the host let nothing go"),
    ("410", "no guest is put out where it can't live", P(Id::R33), "the host would go without for what it had no part in"),
    ("410", "every guest", P(Id::R33), "the guest would go without for what only the host had a part in"),
    ("414", "whoever is its guardian when somebody asks", P(Id::R31), "it had no part in what was done before"),
    ("415", "each table by itself", P(Id::R5), "whoever agreed to the danger let that much go"),
    ("426", "each owner does", N(300), "that it finds every place taken ends no use of its own"),
    ("427", "in any case", P(Id::R31), "what it can't see to is nothing that it did"),
    ("431", "knowing is enough", P(Id::R31), "that it knows of it is nothing that it did"),
    ("431", "only its word", P(Id::R19), "it came to a use that was there first"),
    ("432", "wherever a breach is sure", N(171), "something milder does as well"),
    ("432", "only if it saw it from the start", P(Id::R19), "a breach that is over isn't stopped"),
    ("434", "until somebody has the drone rightly", N(155), "it has no part any more in what it can't avert"),
    ("437", "on a doubt, for all that lasts", P(Id::R9), "there is always a doubt, so nobody could choose for it at all"),
    ("441", "if it has no feature of its own", P(Id::R25), "that nobody knows of one doesn't show that there is none"),
    ("441", "unless its like has argued", P(Id::R25), "that none has so far doesn't show that it can't"),
    ("442", "to one that can give it back", P(Id::R5), "that its owner isn't there lets nothing go"),
    ("442", "not to one that did it for this", P(Id::R5), "that its owner isn't there lets nothing go"),
    ("444", "unless a difference was shown to matter", P(Id::R25), "that nobody has shown one doesn't show that there is none"),
    ("447", "only what the others don't", N(297), "each had a part in all of it"),
    ("458", "only for a deed", N(411), "it saw it coming, and could have stopped it"),
    ("458", "for carelessness too", N(411), "whoever was careless pays, and doesn't go for that"),
    ("460", "whoever hasn't got it", P(Id::R21), "then a snatcher has the say by its wrong"),
    ("461", "only one that saw it", P(Id::R21), "the loss would stay with one that had no part"),
    ("461", "whatever its leave", N(411), "while its leave runs only one that saw it coming goes"),
    ("464", "only its share", N(447), "it owes the whole"),
    ("464", "only one that meant it", P(Id::R21), "the loss would stay with one that had no part"),
    ("473", "the wrong is asked first", N(498), "the last step was the owner's"),
    ("477", "only while it is at it", N(176), "what it says is the threat"),
    ("480", "only one that means it", N(163), "what strikes may be stopped, whatever it believes"),
    ("500", "any of them may be asked", N(498), "the last step was another's"),
    ("510", "only whom it robbed", N(509), "what the stranger had to spend is lost by the theft as well"),
    ("510", "whether or not the stranger spent anything", P(Id::R31), "where nothing was spent it had a part in no loss"),
    ("514", "not where the others would have been enough", N(297), "each had a part in all of it"),
    ("567", "only what the debtor gave away", P(Id::R21), "then to hand a gift on is a way out"),
    ("567", "told of the claim or not", P(Id::R25), "it couldn't tell that anybody would lose by it"),
    ("570", "only what was given afterwards", P(Id::R21), "then to give first and do the wrong after is a way out"),
    ("570", "any gift", P(Id::R31), "its friend had no part in what came later"),
    ("251", "numbers count", N(586), "what one may do isn't lost because others came"),
    ("177", "an attacker is met before it is asked who stands by", N(174), "who stands by did nothing"),
    ("188", "what may argue one day is a fourth kind, with some of the claims", N(145), "either it can argue, or it may one day, or it surely never will"),
    ("189", "a guardian owes no more than it would have cost to hand the drone over", P(Id::R21), "where nobody takes it in for that, the loss stays with the drone"),
    ("246", "it goes as soon as the owner is back", P(Id::R33), "it would be left with no way to be heard"),
    ("248", "each rule is asked by itself", P(Id::R3), "then one act is permitted by one and forbidden by another"),
    ("250", "where guardians' orders clash nothing may be done", P(Id::R9), "then to look after it is forbidden"),
    ("259", "the same terms may be tried again", N(168), "they were tried on it, and failed"),
    ("301", "an act is asked what it would do by itself", N(297), "what was there already is part of what it brings"),
    ("307", "only whoever was silenced by a wrong", N(304), "whoever never spoke for that reason isn't heard either way"),
    ("316", "when one sets out", P(Id::R25), "where somebody is going others can't tell"),
    ("316", "only on landing", P(Id::R19), "whoever can no longer turn away would be stopped"),
    ("336", "a ward shows that it is over", P(Id::R25), "how it is without the ward others can't tell by it"),
    ("409", "it goes back to its owner", N(407), "it would be left with no way to be heard"),
    ("468", "whoever took the last bit", N(297), "without what the others took it would still stand"),
    ("499", "a warning lets the thief off", P(Id::R5), "to be warned lets nothing go"),
    ("502", "the last one goes, or nobody", P(Id::R21), "the loss would stay with one that had no part"),
    ("522", "whoever could have found out", N(290), "nothing showed it that there was something to ask"),
    ("527", "neither may be held until it is known who began", N(372), "whoever was seen to strike has struck"),
    ("529", "its last word, clear or not", N(208), "what it says in a muddle others can't tell from no word"),
    ("530", "all of them may be held", N(185), "one that only may be a danger isn't touched for that"),
    ("531", "whoever remembers it has it, so both do", P(Id::R5), "the old one let nothing go"),
    ("536", "what may argue one day in some machine is a drone", N(145), "what would argue then is the machine"),
    ("539", "whoever only looks for its rule may choose whom to hear", N(485), "what it didn't hear it can't say that it has found out"),
    ("540", "it has died, and both are new", N(535), "each half goes on in the body that it had"),
    ("542", "an empty machine is somebody once a mind is at hand", N(536), "what would argue then would argue in any machine"),
    ("544", "a link that settles for it makes it somebody", N(501), "to settle can't be done for another"),
    ("545", "whoever was let in goes when its day is up", N(498), "whoever chose the last step goes"),
    ("548", "whoever turned it from one owes the other", N(155), "it had no part in the flood"),
    ("566", "whoever takes it on and knows of it frees the one before", P(Id::R21), "then to hand it to one that has nothing is a way out"),
    ("569", "the one before bears all that the friend can't pay", P(Id::R25), "what the friend would lose later it couldn't tell"),
    ("574", "a sign keeps the ground", N(314), "a word stops nobody's use"),
    ("585", "great pain, whether or not one can end it", N(185), "what a hold may do is told by whether it ends when one lets go"),
    ("145", "something else than arguing counts as well, such as feeling", N(589), "what feels others can tell only by how alike it is, and that needs a number"),
    ("297", "each of them", P(Id::R31), "whoever came first brought nothing that was too much"),
    ("297", "nobody, as no one act did it", N(591), "then whoever brings a friend is clear"),
    ("167", "whatever stops it", N(590), "what no payment gives back is left to tell against it"),
    ("167", "never", N(164), "the one in danger would lose as much"),
    ("182", "only when it is sure", P(Id::R33), "while it may go off the neighbour has nothing it can do so as surely to be heard"),
    ("182", "on any doubt", N(582), "where the stop costs as much, nobody is made to lose that on a doubt"),
    ("498", "whoever meant a wrong goes", N(595), "then it had no conduct from its wrong on that kept it heard"),
    ("498", "the wrong is asked first", N(595), "then it had no conduct from its wrong on that kept it heard"),
    ("168", "how alike two cases have to be is for each to say", N(597), "a degree of likeness can’t be found right"),
    ("411", "whoever could have found out", N(597), "how much it would have had to ask is a degree"),
    ("411", "only one that saw it, also when its time is up", N(550), "whose leave is over goes since the thing is another’s"),
    ("292", "what I speak with is my body, whoever lent it", P(Id::R21), "no claim of its lender ends by the use of another"),
    ("196", "to have been able to be heard before one attacked is enough", N(595), "then anything at all may be done to whoever once did a wrong"),
    ("181", "only if it agreed", N(602), "nothing tells against helping it, and it would be left to die"),
    ("181", "unless it said no", N(602), "where it may end worse off, that tells against it"),
    ("242", "one room stays open to all", N(603), "while nobody is there nobody loses by its being taken, and later it is in use"),
    ("163", "if a life hangs on it", N(605), "need tells for the act, and that doesn’t count"),
    ("535", "whoever wakes remembering all of it is the same one", N(607), "then two are the one, or it turns on what was done to another"),
    ("501", "whoever goes on feeling or remembering is the same", N(607), "nobody can tell the one, and the other can be written down"),
    ("176", "after any threat, also one to do what it may do", N(608), "whoever is told so has a way that costs it nothing: to say no"),
    ("31", "to propose is speech", N(608), "then one is safe only by listening to nobody"),
    ("31", "for anything that it kept to itself", N(608), "what takes over nobody uses nobody’s body"),
    ("304", "what was never there can't have been wronged", P(Id::R8), "that is what to refuse R8 means"),
    ("178", "pain is owed for at what it was worth, or not at all", N(610), "the one is a mere word without an upper end, and by the other one gets clear by waiting"),
    ("397", "nothing is owed for what nobody is left to lack", N(610), "that nobody is left is its own doing"),
    ("405 (2)", "it ends there", N(610), "its own wrong made the doubt"),
    ("405 (4)", "whoever takes up a claim has all of it", N(112), "one has of what nobody has as much as one uses"),
    ("509", "whoever does it again loses its standing", N(597), "two is a number, and nothing tells it from one or three"),
    ("135", "its victim's word is enough", N(594), "whoever else is in danger has no way to be sure"),
    ("244", "on a doubt about the norm", N(582), "some norm forbids anything, so anybody might be stopped"),
    ("408", "when its time is up", N(455), "whoever would lose something for good waits"),
    ("408", "by turns, though its owner doesn't want it", N(455), "the thing is its owner’s"),
    ("493", "if the other loses more", P(Id::R31), "another’s want is no act of mine"),
    ("507", "nobody is made to do anything", N(349), "its device runs, and what one's machine does is one's own doing"),
    ("507", "whoever surely knows", P(Id::R31), "whoever had no part answers for nothing"),
    ("507", "on a doubt as well", N(582), "it may have no way to end it"),
    ("507", "nobody is touched any more once the act is done", N(349), "the act goes on as long as the device runs"),
    ("507", "from whoever has it", P(Id::R31), "whoever had no part answers for nothing"),
    ("507", "whatever it costs, and on a doubt as well", N(582), "a voice is gone for good"),
    ("615", "to tell a code is to give something, as work would be", N(349), "what it has going is its own doing, whatever ends it"),
];

/// Do they follow? (#581) Each decision that is said to follow, from premises alone or once some other choice is made: every rival of it has to break something, a sentence of `BROKEN` that ours keeps, or what `ANSWERED` names. That has to be a premise that the decision stands on, or one that is granted, or a result on its way down.
pub(super) fn rivals_are_shut() -> Check {
    use ae_records::grounds::{bottom, stands, Ground::By, Stands, ALL};
    let all = decided();
    let (mut cases, mut bad, mut n, mut asked) = (0u64, vec![], [0u32; 4], BTreeSet::new());
    // what is named for a rival has to be there; each answer is tried on every other decision too, to see that not just anything will do
    let fits = |by: Shuts, rival: &str, b: &ae_records::grounds::Bottom, named: Option<&BTreeSet<&str>>| {
        let there = match by { P(p) => stands(p) == Stands::Granted || b.premises.contains(&p), N(k) => b.results.contains(&k) };
        [there, named.is_none_or(|n| n.contains(rival))]
    };
    let mut elsewhere = [0u32; 4];
    for (of, _) in ALL.iter().filter(|g| matches!(g.1, By(_))) {
        let b = bottom(of);
        let coded: Vec<&Decided> = all.iter().filter(|d| d.of.strip_prefix('#') == Some(*of)).collect();
        let by_hand: Vec<_> = ANSWERED.iter().filter(|a| a.0 == *of).collect();
        n[0] += 1;
        let mut named = BTreeSet::new();
        for d in &coded {
            let ws = worlds(d.facts);
            let breaks = |r: Rule| -> BTreeSet<&str> {
                let at = |s: &&Broken| ws.iter().any(|(k, w)| (s.2)(d.kind, &|f: F| d.facts.iter().position(|&g| g == f).map(|i| k >> i & 1 == 1), r(w)));
                BROKEN.iter().filter(at).map(|s| s.1).collect()
            };
            let ours = breaks(d.ours);
            for (name, rival) in &d.rivals {
                cases += ws.len() as u64;
                named.insert(*name);
                if !breaks(*rival).is_subset(&ours) {
                    n[1] += 1;
                } else if by_hand.iter().any(|a| a.1 == *name) {
                    n[2] += 1;
                } else {
                    bad.push(format!("#{of}: what shuts \"{name}\"?"));
                }
            }
        }
        if coded.is_empty() {
            if by_hand.is_empty() {
                bad.push(format!("#{of}: name a rival of it, and what shuts it"));
            }
            n[3] += by_hand.len() as u32;
        }
        for a in ANSWERED.iter().filter(|a| a.0 != *of) {
            let [there, rival] = fits(a.2, a.1, &b, Some(&named));
            elsewhere[usize::from(there) + 2 * usize::from(rival)] += 1;
        }
        for a in &by_hand {
            asked.insert((a.0, a.1));
            if fits(a.2, a.1, &b, (!coded.is_empty()).then_some(&named)) != [true, true] {
                bad.push(format!("#{of}: \"{}\" isn't a rival of it, or it doesn't stand on what shuts that", a.1));
            }
        }
    }
    bad.extend(ANSWERED.iter().filter(|a| !asked.contains(&(a.0, a.1))).map(|a| format!("#{}: answered in `ANSWERED`, and follows from nothing", a.0)));
    if !bad.is_empty() {
        return Err(format!("{}: {}", bad.len(), bad.join("\n")));
    }
    counts(format!("{n:?} {elsewhere:?}"), "[245, 79, 178, 85] [34455, 30251, 47, 151]")?;
    Ok(cases)
}

/// Why a fact counts at all (#619): what shuts the rival "that makes no difference", for facts on which ours and every rival that was named turn.
const COUNTS: &[(F, Shuts, &str)] = &[
    (F::let_go, P(Id::R5), "whoever lets go has done with it"),
    (F::did, P(Id::R31), "nobody answers for what it had no part in"),
    (F::wrong, P(Id::R31), "what it did is its part"),
    (F::meant, P(Id::R31), "so is what it meant"),
    (F::saw, P(Id::R31), "so is what it saw coming"),
    (F::could, P(Id::R31), "so is what it could have told"),
    (F::avert, P(Id::R31), "nobody has a part in what it couldn't help"),
    (F::third, P(Id::R31), "what another did is the other's"),
    (F::o_part, P(Id::R31), "the same of the other"),
    (F::o_knew, P(Id::R31), "the same of the other"),
    (F::agreed, P(Id::R5), "its word about its own"),
    (F::says_no, P(Id::R5), "its word about its own"),
    (F::o_agreed, P(Id::R5), "the other's word about its own"),
    (F::grave, N(167), "no such loss is put on one to spare another a lesser one"),
    (F::o_grave, N(167), "no such loss is put on one to spare another a lesser one"),
    (F::going, N(196), "force ends with what it stops"),
    (F::sure, N(582), "a maybe is no ground against somebody that did nothing"),
    (F::shown, P(Id::R25), "what is permitted turns on what others can tell"),
    (F::less, P(Id::R28), "no more than is enough"),
    (F::idle, N(563), "its owner may begin at any moment"),
    (F::keeps, P(Id::R31), "to keep something is a part in what it does"),
    (F::first, N(455), "where neither had a part it is the first owner's"),
    (F::o_first, N(455), "where neither had a part it is the first owner's"),
    (F::let_in, N(157), "whoever was let in is there by the other's act"),
    (F::over, N(157), "whoever was let in is there by the other's act, and as long as that said"),
    (F::o_back, N(408), "only what is lost for good has to fall on one of them"),
    (F::gave_up, N(345), "a claim reaches what it reached before, and no more"),
    (F::o_paid, N(345), "a claim reaches what it reached before, and no more"),
];

/// What nobody asked (#619). Of each decision and each fact on which it turns: does every rival that was named turn on that fact too? Then nobody asked whether it should count, and `COUNTS` has to say why it does.
/// Counted: the pairs; those that nobody asked about; and how many facts these are.
pub(super) fn not_asked_why() -> Check {
    let (mut pairs, mut granted, mut facts) = (0u32, 0u32, BTreeSet::new());
    for d in &decided() {
        let ws = worlds(d.facts);
        for (i, &f) in d.facts.iter().enumerate().filter(|(i, _)| turning(d.ours, &ws, *i) != (0, 0)) {
            pairs += 1;
            if d.rivals.iter().all(|r| turning(r.1, &ws, i) != (0, 0)) {
                granted += 1;
                facts.insert(f);
                if !COUNTS.iter().any(|c| c.0 == f) {
                    return fail("no rival asks why this counts, and no ground is named for it", (d.of, f, say(f)));
                }
            }
        }
    }
    if let Some(c) = COUNTS.iter().find(|c| match c.1 { P(_) => false, N(n) => ae_records::result(n).is_none() }) {
        return fail("no such ground", (c.0, c.2));
    }
    counts(format!("{pairs} {granted} {}", facts.len()), "376 127 26")?;
    Ok(u64::from(pairs))
}
