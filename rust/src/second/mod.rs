//! Results that were proved in Lean only, written a second time from their descriptions and tested by brute force over
//! small cases (`ae justify second`; ../docs/premises.md #107–#112, #122–#164 and #166–#278). As in wrongs.rs, agreement shows that two
//! ways of writing a definition match, not that the definition is the right one.
//!
//! - `goods.rs`: whose a thing is, what a use needs, when it is over, and what a ledger can show;
//! - `need.rs`: need, want and surplus against title;
//! - `bodies.rs`: who counts, drones and their guardians, and whoever can't be asked;
//! - `force.rs`: defence, holding, danger, threats, and what is owed after a wrong;
//! - `arguing.rs`: what a claim is open to, what a norm must be like, rival norms side by side;
//! - `tables.rs`: the joint checks: many rules put on the same situations, looking for two that disagree.

mod goods;
mod need;
mod bodies;
mod force;
mod arguing;
mod tables;

use {goods::*, need::*, bodies::*, force::*, arguing::*, tables::*};
use rustc_hash::FxHashSet;

type Check = Result<u64, String>;

fn sub(a: u32, b: u32) -> bool {
    a & !b == 0
}

fn bits(m: u32, n: u32) -> impl Iterator<Item = u32> {
    (0..n).filter(move |i| m >> i & 1 == 1)
}

fn fail<T: std::fmt::Debug>(what: &str, case: T) -> Check {
    Err(format!("{what}: {case:?}"))
}

pub fn report() -> String {
    let mut out = String::from("results proved in Lean, written a second time and tested over small cases\n\n");
    let checks: [(&str, &str, fn() -> Check); 143] = [
        ("force where act and dialogue share something", "#107", interests),
        ("partners come in by every owner's word", "#108", consent),
        ("a thing that holds so many users", "#109", crowd),
        ("the needy first", "#110, #126", need),
        ("evidence: access and a copy", "#111", evidence),
        ("when uses fill the whole", "#112", whole),
        ("claims and wrongs in turn: one division", "#123, #136", turns),
        ("a loss its victim could have averted", "#123, #133", averting),
        ("who bears a loss", "#124, #138", bearer),
        ("a pause or an end", "#125, #134", pauses),
        ("what spoils a use", "#127", fitness),
        ("who is held, and what it does to a debt", "#130, #131", holding),
        ("goods a debtor passes on or uses up", "#129, #136", deals),
        ("the claim follows the place", "#132", places),
        ("letting a held attacker go: one rule", "#135", release),
        ("an owner gone without a will", "#137", estates),
        ("a reserve that keeps up with arrivals", "#138", arrivals),
        ("whom doubt protects", "#139", protection),
        ("need and consent on record: one verdict each", "#142", accounts),
        ("the needy first, or enough left for them", "#143", spare),
        ("strangers: ask to stand down first", "#146", asking),
        ("one standard of proof, and no degree short of it", "#156", proof),
        ("whom a ship's owner may put out", "#157", aboard),
        ("title read off a ledger of signed entries", "#158", ledger),
        ("liars and the ledger", "#159", liars),
        ("defence: who has to give way", "#160", regain),
        ("the speaker's own contradiction", "#161", standing),
        ("killing in defence", "#162", lethal),
        ("a danger that has done no wrong", "#163", blameless),
        ("how much force is too much", "#164", stakes),
        ("seizing a body and taking a thing", "#166", seized),
        ("lesser force, kind by kind", "#167", kinds),
        ("someone who may be there", "#168", precedent),
        ("holding an attacker", "#169", paused),
        ("evidence in another's hands", "#170", elsewhere),
        ("the defender's own risk", "#171", risk),
        ("witnesses that share a source", "#172", sources),
        ("someone left tied up", "#173", bound),
        ("harm to bystanders", "#174", aside),
        ("stolen keys", "#175", keys),
        ("threats without a weapon in sight", "#176", threats),
        ("the rules of force together", "#177", together_force),
        ("pain, and a death", "#178", pain),
        ("a ground for the aggressor's risk", "#179", ground),
        ("by another's hand", "#180", anothers_hand),
        ("one that can't be asked", "#181", unasked),
        ("a danger that has hurt nobody", "#182", mere_danger),
        ("who bears a doubt", "#183", who_bears_doubt),
        ("doing the like oneself", "#184", doing_the_like),
        ("help among the rules of force", "#185", aided),
        ("a no cried out in panic", "#186", cried_no),
        ("what a guardian may do", "#187", keeper),
        ("robot, drone or good", "#188", three_kinds),
        ("a drone that nobody wants", "#189", unwanted),
        ("guardians among the rules of force", "#190", guardians_together),
        ("whoever asks", "#191", whoever_asks),
        ("an objection counts the same whoever raises it", "#192", raised_for_another),
        ("what an objection needs", "#193", heard_whatever),
        ("why may I not use this?", "#194", why_not),
        ("when is a use over?", "#195", when_over),
        ("the road from objections and the rules of force", "#196", road_together),
        ("pay or be seized", "#197", pay_or_be_seized),
        ("a hold that nothing could end", "#198", way_out),
        ("which answers can count", "#199", which_answers),
        ("need against surplus", "#200", need_against_surplus),
        ("is every return a new use", "#201", every_return),
        ("can its errors come out", "#202", errors_come_out),
        ("when a held attacker is cleared", "#203", trials),
        ("does openness ask for an answer", "#204", answers_follow),
        ("what openness says of the answers", "#205", openness_floor),
        ("the second kidney", "#206", second_kidney),
        ("claims on what others have to spare", "#207", surplus_claims),
        ("what neglect silences", "#208", silencing),
        ("I answer whatever reaches me", "#209", what_reaches),
        ("being heard some day", "#210", heard_some_day),
        ("can a cap be enforced", "#211", a_cap),
        ("an equal start, then title", "#212", equal_start),
        ("a norm that can be found", "#213", can_be_found),
        ("the duty to rescue", "#214", duty_to_help),
        ("bread for the starving", "#215", starving),
        ("Kant on whose will binds", "#216", kants_state),
        ("forced joining", "#217", forced_joining),
        ("punishment for its own sake", "#218", punishing),
        ("the later results and the rules of force", "#219", later_together),
        ("forfeiture and estoppel", "#220", forfeiture),
        ("refusing to deal", "#221", refusing),
        ("silence is not letting go", "#222", silent_owner),
        ("titles whose history is lost", "#223", lost_history),
        ("a winter whose length nobody knows", "#224", unknown_winter),
        ("the only one that would take it", "#225", only_taker),
        ("title, doubt and bread among the rules of force", "#226", things_together),
        ("neglect is no act", "#227", neglected),
        ("land that several used", "#228", used_by_several),
        ("two that starve, and one loaf", "#229", two_starve),
        ("can a wrong be superseded", "#230", superseded),
        ("uses, signs and two takers among the rules of force", "#231", uses_together),
        ("the last water hole", "#232", water_hole),
        ("serious harm short of death", "#233", harm_short_of_death),
        ("need that doesn't end", "#234", need_without_end),
        ("the extortionate offer", "#235", extortionate_offer),
        ("need among the rules, and two measures of loss", "#236", need_together),
        ("the exception for hunger dropped", "#237", hunger_dropped),
        ("can need be shown without assuming it", "#238", need_unproved),
        ("a ground for looking at acts", "#239", whoever_moves_a_loss),
        ("title that yields in want, beside title", "#240", title_that_yields),
        ("arguing against acting", "#241", arguing_or_acting),
        ("one room kept open", "#242", one_room_kept),
        ("left able, told without title", "#243", left_able),
        ("doubt about the norm", "#244", doubt_about_the_norm),
        ("claims that count while pressed", "#245", while_pressed),
        ("the later results together", "#246", later_results_together),
        ("a drone in an empty room", "#247", drone_in_a_room),
        ("every rule on conduct in one table", "#248", one_table),
        ("several at once", "#249", several_at_once),
        ("guardians orders in the one table", "#250", orders_in_the_table),
        ("adding up losses over people", "#251", adding_up),
        ("rival norms side by side", "#252", side_by_side),
        ("acts that lead to a dead end", "#253", dead_ends),
        ("by the other's own norm, or none", "#254", by_its_own_norm),
        ("which division rivals could accept", "#255", a_division),
        ("one robot as a domain", "#256", one_alone),
        ("leave to go, among the rules", "#257", leave_to_go),
        ("whoever denies the model", "#258", deniers),
        ("when it attacks again", "#259", again),
        ("before the count", "#260", before_the_count),
        ("alliances one may leave", "#261", allies),
        ("what the answer that counts rests on", "#262", which_answer),
        ("say it elsewhere: from let me finish to let me have", "#263", say_it_elsewhere),
        ("worse off than if you had never come", "#264", if_you_had_never_come),
        ("whoever claims nothing", "#265", claims_nothing),
        ("must one alliance win", "#266", must_one_win),
        ("#257 to #266 among the rules on conduct", "#267", rules_on_moving),
        ("what a loss is told from", "#268", told_from_what),
        ("need first and then title, beside title", "#269", need_then_title),
        ("can R5, R23 and R37 be refused?", "#270", can_be_refused),
        ("do alliances settle or fight?", "#271", settle_or_fight),
        ("whoever can argue only in part", "#272", only_in_part),
        ("what need can't end", "#273", need_cant_end),
        ("later is never", "#274", later_is_never),
        ("when the want came", "#275", when_want_came),
        ("leave untold", "#276", leave_untold),
        ("why arguing", "#277", why_arguing),
        ("all ones time", "#278", all_ones_time),
    ];
    for (what, result, check) in checks {
        out += &match check() {
            Ok(n) => format!("  {what:<48} {result:<11} holds in all {n} cases\n"),
            Err(e) => format!("  {what:<48} {result:<11} FAILS: {e}\n"),
        };
    }
    out += "\nnot checked here: #122, whose events with co-owners, loans and agents only Lean runs; #126 on common ownership, which\nwould only repeat its definition; #128, which speaks of every length at once (#125's check covers its cases)\n";
    out
}

#[cfg(test)]
mod tests {
    #[test]
    fn holds() {
        assert!(!super::report().contains("FAILS"), "{}", super::report());
    }
}
