//! Results that were proved in Lean only, written a second time from their descriptions and tested by brute force over
//! small cases (`ae justify second`; ../../docs/premises.md #107–#112, #122–#164 and #166–#550; the searches of the withdrawn #215, #224, #233 and #234 are gone). As in wrongs.rs, agreement shows that two
//! ways of writing a definition match, not that the definition is the right one.
//!
//! - `goods.rs`: whose a thing is, what a use needs, when it is over, and what a ledger can show;
//! - `need.rs`: need, want and surplus against title;
//! - `bodies.rs`: who counts, drones and their guardians, and whoever can't be asked;
//! - `force.rs`: defence, holding, danger, threats, and what is owed after a wrong;
//! - `arguing.rs`: what a claim is open to, what a norm must be like, rival norms side by side;
//! - `tables.rs`: the joint checks: many rules put on the same situations, looking for two that disagree;
//! - `terms.rs`: the words that several tables use, with all their values;
//! - `premises.rs`: the premises of the small model, each in one place, and what rests on them;
//! - `variants.rs`: rivals of our choices, switched on in the two tables;
//! - `verdicts.rs`: what docs/criticisms.md says that the model permits, asked of the two tables;
//! - `decided.rs`: the decisions and their rivals as code, over one list of facts;
//! - `faculties.rs`: what it takes to argue, which of it can be handed on, and what one is that has lost some;
//! - `priorities.rs`: ten questions for a new case, in order, put to every decision;
//! - `register.rs`: every decision, whether it is in use, its weight, and the six priorities.

mod goods;
mod need;
mod bodies;
mod force;
mod arguing;
mod tables;
mod terms;
mod premises;
mod variants;
mod verdicts;
mod decided;
mod faculties;
mod notes;
pub mod pages;
mod priorities;
mod register;

use {goods::*, need::*, bodies::*, force::*, arguing::*, tables::*, terms::*, premises::*, variants::*, decided::{decisions_as_code, not_asked_why}, faculties::{handed_on, old_words}, priorities::priorities, register::{mirror_images, register, under_priorities}};
use rustc_hash::FxHashSet;

pub use {decided::rules_side_by_side, premises::{core, core_table}, register::decisions, tables::SIX, verdicts::verdicts};

type Check = Result<u64, String>;

fn sub(a: u32, b: u32) -> bool {
    a & !b == 0
}

fn bits(m: u32, n: u32) -> impl Iterator<Item = u32> {
    (0..n).filter(move |i| m >> i & 1 == 1)
}

fn fail<T: std::fmt::Debug, R>(what: &str, case: T) -> Result<R, String> {
    Err(format!("{what}: {case:?}"))
}

/// Rules that speak of one case, each with its answer: whether two pull apart, and which. Used by the tables that put older rules side by side.
fn pull_apart(says: &[(u32, bool)], clashes: &mut std::collections::BTreeMap<(u32, u32), u32>) -> bool {
    let (yes, no): (Vec<_>, Vec<_>) = says.iter().copied().partition(|s| s.1);
    for a in &yes {
        for b in &no {
            *clashes.entry((a.0, b.0)).or_default() += 1;
        }
    }
    !yes.is_empty() && !no.is_empty()
}

/// The counts of a check. The texts quote them, so a change in one fails it; with `AE_SHOW=1` they are shown instead.
fn counts(got: String, quoted: &str) -> Result<(), String> {
    if std::env::var("AE_SHOW").is_ok() {
        println!("{got}");
    } else if got != quoted {
        return Err(format!("counts: {got:?}, and not {quoted:?}"));
    }
    Ok(())
}

pub fn report() -> String {
    let mut out = String::from("results proved in Lean, written a second time and tested over small cases\n\n");
    let checks: [(&str, &str, fn() -> Check); 483] = [
        ("a proposal in disguise", "#31", disguised),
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
        ("the line at arguing", "#145", line_at_arguing),
        ("strangers: ask to stand down first", "#146", asking),
        ("what leaving enough costs", "#151", enough_left),
        ("one standard of proof, and no degree short of it", "#156", proof),
        ("whom a ship's owner may put out", "#157", aboard),
        ("title read off a ledger of signed entries", "#158", ledger),
        ("liars and the ledger", "#159", liars),
        ("defence: who has to give way", "#160", regain),
        ("the speaker's own contradiction", "#161", standing),
        ("killing in defence", "#162", lethal),
        ("a danger that has done no wrong", "#163", blameless),
        ("how much force is too much", "#164", stakes),
        ("what an intuition can show", "#165", intuitions),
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
        ("Kant on whose will binds", "#216", kants_state),
        ("forced joining", "#217", forced_joining),
        ("punishment for its own sake", "#218", punishing),
        ("the later results and the rules of force", "#219", later_together),
        ("forfeiture and estoppel", "#220", forfeiture),
        ("refusing to deal", "#221", refusing),
        ("silence is not letting go", "#222", silent_owner),
        ("titles whose history is lost", "#223", lost_history),
        ("the only one that would take it", "#225", only_taker),
        ("title, doubt and bread among the rules of force", "#226", things_together),
        ("neglect is no act", "#227", neglected),
        ("land that several used", "#228", used_by_several),
        ("two that starve, and one loaf", "#229", two_starve),
        ("can a wrong be superseded", "#230", superseded),
        ("uses, signs and two takers among the rules of force", "#231", uses_together),
        ("the last water hole", "#232", water_hole),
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
        ("let finish", "#279", let_finish),
        ("foreseen want", "#280", foreseen_want),
        ("never question", "#281", never_question),
        ("the latest together", "#282", latest_together),
        ("going on", "#283", going_on),
        ("within a body", "#284", within_a_body),
        ("bodies together", "#285", bodies_together),
        ("killing or not", "#286", killing_or_not),
        ("for an act", "#287", for_an_act),
        ("washed in", "#288", adrift_together),
        ("where harm comes from", "#289", where_harm_comes_from),
        ("what one could tell", "#290", what_one_could_tell),
        ("loss, cost and force", "#291", answers_together),
        ("lent reason", "#292", lent_reason),
        ("the robbed", "#293", the_robbed),
        ("title by dates", "#294", by_dates),
        ("who may lose", "#295", who_may_lose),
        ("over and over", "#296", over_and_over),
        ("no one act", "#297", no_one_act),
        ("parts together", "#298", parts_together),
        ("how a state comes about", "#299", riders),
        ("effects too small", "#300", small_effects),
        ("smoke and free riders", "#301", smoke_together),
        ("fish in a lake", "#302", the_lake),
        ("again and again", "#303", again_and_again),
        ("who has to be answered", "#304", who_is_answered),
        ("who came first, in doubt", "#305", order_in_doubt),
        ("always outvoted", "#306", always_outvoted),
        ("who is answered, among drones", "#307", drones_answered),
        ("born with nothing", "#308", born_with_nothing),
        ("minds made to agree", "#309", made_to_agree),
        ("finders", "#310", finders),
        ("conduct, once more", "#311", conduct_again),
        ("who has to agree", "#312", who_must_agree),
        ("the equal start, once more", "#313", equal_start_again),
        ("what a taking brings", "#314", what_it_brings),
        ("chances and uses", "#315", chances_and_uses),
        ("when a use begins", "#316", when_a_use_begins),
        ("goods, once more", "#317", goods_once_more),
        ("two registers", "#318", two_registers),
        ("enough for the others", "#319", enough_for_the_others),
        ("as many as possible", "#320", as_many_as_possible),
        ("weighed or not", "#321", weighed_or_not),
        ("why finish there", "#322", why_finish_there),
        ("only the last one", "#323", only_the_last_one),
        ("a minimum with a mark", "#324", a_marked_minimum),
        ("one measure for a loss", "#325", one_measure),
        ("every use beside the older rules", "#326", every_use_and_older_rules),
        ("three questions about a loss", "#327", three_questions),
        ("what nobody could need", "#328", what_nobody_could_need),
        ("the worst that is permitted", "#329", worst_permitted),
        ("seed and work", "#330", seed_and_work),
        ("survival as a measure", "#331", whose_survival),
        ("one ground, both ways", "#332", one_ground_both_ways),
        ("pooling land", "#333", pooled_land),
        ("a mark besides arguing", "#334", a_further_mark),
        ("old news", "#335", old_news),
        ("old clearances", "#336", cleared_once),
        ("the last loaf", "#337", last_loaf),
        ("walls and debts", "#338", walled),
        ("the last loaf beside older debts", "#339", loaf_and_debts),
        ("when a way is let go", "#340", letting_go),
        ("put out to die", "#341", put_out_to_die),
        ("nobody put out to die, beside the older rules", "#342", mend_beside),
        ("the same measure elsewhere", "#343", same_measure),
        ("who is it that is out there", "#344", who_is_it),
        ("a voice, a gift and a door beside the older rules", "#345", three_beside),
        ("who began", "#346", who_began),
        ("several adrift and too few berths", "#347", few_berths),
        ("the last gift in the combined model", "#348", last_gift),
        ("what doing nothing is", "#349", doing_nothing),
        ("knife edges", "#350", knife_edges),
        ("whose ward", "#351", whose_ward),
        ("things in one table", "#352", things_in_one_table),
        ("the layers in pairs", "#353", layers_in_pairs),
        ("rivals switched on", "#354", variants),
        ("half done", "#355", half_done),
        ("deals in one table", "#356", deals_in_one_table),
        ("chains of deals", "#357", chains),
        ("what only one side knows", "#358", unseen),
        ("what an exception rests on", "#359", exceptions),
        ("who bears the wait", "#360", who_bears_the_wait),
        ("neglect in one table", "#361", neglect),
        ("a chain and several creditors", "#362", many_creditors),
        ("what the surgery was for", "#363", what_it_was_for),
        ("what counts against a rule", "#364", what_counts),
        ("what wasn't said", "#365", unsaid),
        ("grounds for the bare decisions", "#366", grounds),
        ("what it was handed over for", "#367", what_for),
        ("deals again, beside the older rules", "#368", deals_again),
        ("what takes and what gives", "#369", takes_and_gives),
        ("who pays, in one table", "#370", who_pays_table),
        ("deals and things joined", "#371", deals_and_things),
        ("whose certainty counts", "#372", whose_certainty),
        ("what older results ask before the tables", "#373", asked_before),
        ("the later premises in the first test", "#374", old_and_new),
        ("three conventions switched on", "#375", three_conventions),
        ("threats and partners in the first test", "#376", partners_and_threats),
        ("the eight questions with one another", "#377", questions_together),
        ("neglect and conduct joined", "#378", neglect_and_conduct),
        ("neglect and goods, in time", "#379", help_in_time),
        ("a third robot in the first test", "#380", third_robot),
        ("the two-robot results with more robots", "#381", more_robots),
        ("one thing that would help, and two claims", "#382", two_claims),
        ("the later buyer", "#383", later_buyer),
        ("what is left of the fifteen conventions", "#384", what_is_left),
        ("maxims over the tables", "#385", maxims),
        ("thefts and burdens with a third robot", "#386", thirds_things),
        ("which changes to a thing are idle", "#387", idle_change),
        ("how much of title each premise holds", "#388", what_each_settles),
        ("who sends whom elsewhere", "#389", sent_elsewhere),
        ("holds on bodies in a ring", "#390", three_in_a_ring),
        ("want counted without the thing", "#391", want_without),
        ("whose loss counts after a taking", "#392", kept_by_a_wrong),
        ("every way to refuse to let one finish", "#393", refusing_p3),
        ("which interruptions end a use", "#394", put_out),
        ("what is surely to spare, and who can tell", "#395", great_stores),
        ("the six questions and the table", "#396", six_questions),
        ("what a death is owed", "#397", death_owed),
        ("a guardian's leave to kill", "#398", guardians_leave),
        ("a death, beside the older rules", "#399", death_beside),
        ("the choices against one another", "#400", choices_joined),
        ("where the five rules come from", "#401", five_rules),
        ("the small model against itself", "#402", core_joined),
        ("the wording of P1 to P5", "#403", papers_wording),
        ("the papers' sentences on force", "#404", force_wording),
        ("the last three choices", "#405", last_three),
        ("the questions of the small model", "#406", core_questions),
        ("a voice that two need", "#407", hard_loans),
        ("one state, two descriptions", "#408", same_states),
        ("one act in two tables", "#409", one_act_two_tables),
        ("a guest and the air", "#410", guest_and_air),
        ("wards and rooms", "#411", wards_and_rooms),
        ("whoever makes a point of not asking", "#412", not_asking),
        ("whose death", "#413", whose_death),
        ("wards and harms", "#414", wards_and_harms),
        ("who owes, in three tables", "#415", who_owes_thrice),
        ("two rivals and things", "#416", rivals_and_things),
        ("friends and things", "#417", friends_and_things),
        ("permitted force and payment", "#418", force_and_payment),
        ("in another's hands", "#419", in_anothers_hands),
        ("robbed, and silent", "#420", robbed_and_silent),
        ("through several hands", "#421", through_several_hands),
        ("robbed of a drone", "#422", robbed_of_a_drone),
        ("waiting through several hands", "#423", waiting_through_hands),
        ("two dangers", "#424", two_dangers),
        ("you had your turn", "#425", you_had_your_turn),
        ("together the owners", "#426", together_the_owners),
        ("taken on a doubt", "#427", taken_on_a_doubt),
        ("helpless, through several hands", "#428", helpless_through_hands),
        ("been told", "#429", been_told),
        ("whoever had it before", "#430", whoever_had_it),
        ("knew, or agreed", "#431", knew_or_agreed),
        ("a careless guardian", "#432", careless_guardian),
        ("perhaps let go of", "#433", perhaps_let_go),
        ("a need, out of hand", "#434", need_out_of_hand),
        ("how alike", "#435", how_alike),
        ("whoever burns its boats", "#436", burnt_boats),
        ("an operation on a doubt", "#437", operate_on_a_doubt),
        ("not needed, or not used", "#438", not_needed_or_not_used),
        ("to find it, and to fetch it", "#439", find_and_fetch),
        ("to look away, and be paid", "#440", to_look_away),
        ("how it is shown that one can't argue", "#441", shown_by_trying),
        ("a home given up before", "#442", given_up_before),
        ("#431-#442 beside the older rules", "#443", newest_together),
        ("alike enough", "#444", alike_enough),
        ("it thought they knew", "#445", thought_they_knew),
        ("a search that costs more than the thing", "#446", dearer_than_the_thing),
        ("several thieves and one search", "#447", several_thieves),
        ("put out, and then?", "#448", put_out_and_then),
        ("round and round", "#449", round_and_round),
        ("settled already", "#450", settled_already),
        ("who has to agree", "#451", who_has_to_agree),
        ("whatever happens", "#452", whatever_happens),
        ("want of one's own making", "#453", want_of_ones_making),
        ("neither had a part", "#454", neither_had_a_part),
        ("whoever was first", "#455", the_first_has_it),
        ("stolen or destroyed", "#456", stolen_or_destroyed),
        ("once, and never again", "#457", once_and_never_again),
        ("left to rot", "#458", left_to_rot),
        ("sold after the wrong", "#459", sold_after_the_wrong),
        ("snatched", "#460", snatched),
        ("by mistake", "#461", by_mistake),
        ("enough for both", "#462", enough_for_both),
        ("the buyer would die too", "#463", buyer_would_die_too),
        ("together", "#464", together_by_mistake),
        ("at the door", "#465", at_the_door),
        ("in the doorway", "#466", in_the_doorway),
        ("one fire", "#467", one_fire),
        ("bit by bit", "#468", bit_by_bit),
        ("able to go again", "#469", able_to_go_again),
        ("a small loss", "#470", small_losses),
        ("adrift, once more", "#471", adrift_once_more),
        ("one that takes it in", "#472", taken_in),
        ("whoever chose it", "#473", whoever_chose_it),
        ("a seat that is sure", "#474", sure_seat),
        ("back in time", "#475", back_in_time),
        ("to sell and to eat", "#476", sell_or_eat),
        ("at its price", "#477", at_its_price),
        ("threatened into it", "#478", threatened_into_it),
        ("lent till a day", "#479", lent_till_a_day),
        ("a mistake that kills", "#480", mistake_that_kills),
        ("the like for the like", "#481", like_for_like),
        ("whose doubt", "#482", whose_doubt),
        ("two in one body", "#483", two_in_one_body),
        ("worth more than the debt", "#484", worth_more_than_the_debt),
        ("found right", "#485", found_right),
        ("both ways", "#486", both_ways),
        ("found, and the silent one", "#487", found_and_silent),
        ("weighed, and by whom", "#488", weighed_by_whom),
        ("to walk off", "#489", walked_off),
        ("premises that can be met", "#490", can_be_met),
        ("rules that can be met", "#491", rules_met),
        ("and everybody else", "#492", everybody_else),
        ("without its consent", "#493", without_consent),
        ("asked of each conduct", "#494", asked_of_each),
        ("against whom", "#495", against_whom),
        ("when an act has begun", "#496", when_begun),
        ("from may to must keep off", "#497", keep_off),
        ("the last that could have kept both", "#498", last_choice),
        ("the decisions as code", "#499", decisions_as_code),
        ("one after the other", "#500", one_by_one),
        ("what can be handed on", "#501", handed_on),
        ("whoever answers has nothing to give", "#502", nothing_to_give),
        ("sold, and wanted back", "#503", sold_loaf),
        ("questions for a new case, in order", "#504", priorities),
        ("where each premise is in the code", "#505", where_they_are),
        ("P5 asked of the table of things", "#506", one_measure_of_things),
        ("what only it can stop", "#507", only_it_can_stop),
        ("poured together", "#508", poured_together),
        ("stolen twice", "#509", stolen_twice),
        ("every time somebody else", "#510", every_time_another),
        ("sold with my beam in it", "#511", sold_with_it),
        ("over the fence", "#512", over_the_fence),
        ("light from the side", "#513", light_from_the_side),
        ("one lock against several", "#514", one_lock),
        ("the decisions in one register", "#515", register),
        ("the premises under six priorities", "#516", under_priorities),
        ("the small model from nine suppositions", "#517", from_nine),
        ("the six priorities, tried blind", "#518", tried_blind),
        ("mirror images", "#519", mirror_images),
        ("what the others say of a use", "#520", what_others_say_of_a_use),
        ("taken while it was silent", "#521", while_it_was_silent),
        ("careless", "#522", careless),
        ("the last step in the six questions", "#523", the_last_step),
        ("what only it can stop, in the six questions", "#525", only_it_can_stop_in_six),
        ("each sentence left out", "#526", left_out),
        ("two that fight, one by one", "#527", one_by_one_in_a_fight),
        ("one case granted", "#528", one_case_granted),
        ("old words, stolen keys", "#529", old_words),
        ("one of several", "#530", one_of_several),
        ("copied", "#531", copied),
        ("left to a machine", "#532", left_to_a_machine),
        ("taken off its back", "#533", taken_off_its_back),
        ("not by the weather", "#534", not_by_the_weather),
        ("moved or dead", "#535", moved_or_dead),
        ("on a shelf", "#536", on_a_shelf),
        ("if I am late", "#537", if_i_am_late),
        ("you watched me build", "#538", you_watched_me_build),
        ("only a guess", "#539", only_a_guess),
        ("cut in two", "#540", cut_in_two),
        ("somebody else's drought", "#541", somebody_elses_drought),
        ("what is added", "#542", what_is_added),
        ("One flood for us both", "#543", one_flood),
        ("Half of the thinking", "#544", half_of_the_thinking),
        ("Until Friday", "#545", until_friday),
        ("as far as the word reaches", "#546", as_far_as_the_word),
        ("and if both did it", "#547", and_if_both),
        ("turned from one of us", "#548", turned_from_one),
        ("nobody told me", "#549", nobody_told_me),
        ("when the word ends", "#550", when_the_word_ends),
        ("led by a lie", "#552", led_by_a_lie),
        ("for its own sake", "#553", for_its_own_sake),
        ("without R38", "#554", without_r38),
        ("said without knowing", "#555", said_without_knowing),
        ("by what it did", "#556", by_what_it_did),
        ("two ways apart", "#557", two_ways_apart),
        ("without R28", "#558", without_r28),
        ("when it couldn't go", "#559", when_it_couldnt_go),
        ("nobody asked", "#560", nobody_asked),
        ("who made you", "#561", who_made_you),
        ("what hangs on a word", "#562", what_hangs_on_a_word),
        ("its owner's to say", "#563", its_owners_to_say),
        ("stepped round", "#564", decided::stepped_round),
        ("who can make it so", "#565", decided::who_can_make_it_so),
        ("to one with nothing", "#566", to_one_with_nothing),
        ("gifts among friends", "#567", gifts_among_friends),
        ("a word changes nothing", "#568", a_word_changes_nothing),
        ("good for a part", "#569", good_for_a_part),
        ("given away before the wrong", "#570", given_before),
        ("read one by one", "#571", decided::read_one_by_one),
        ("who turns the tables", "#572", who_turns_the_tables),
        ("sure of a spare one", "#573", sure_of_a_spare_one),
        ("behind a sign", "#574", behind_a_sign),
        ("two at a time", "#572", two_at_a_time),
        ("the granary attacked", "#575", the_granary_attacked),
        ("what keeps nobody alive", "#576", keeps_nobody_alive),
        ("a number can't be found", "#577", a_number_cant_be_found),
        ("the same bar for everybody", "#579", the_same_bar),
        ("likelier than you", "#580", likelier_than_you),
        ("what shuts the rivals", "#581", decided::rivals_are_shut),
        ("sure, or maybe", "#582", sure_or_maybe),
        ("shown that one should ask", "#583", shown_to_ask),
        ("only words", "#584", only_words),
        ("which pain counts", "#585", which_pain),
        ("because others are there", "#586", because_others_are_there),
        ("what is left of three premises", "#587", three_premises),
        ("clear by a further wrong", "#588", clear_by_a_wrong),
        ("what feels, and what argues", "#589", what_feels),
        ("what is still missing when all is paid", "#590", still_missing),
        ("nobody gets clear by company", "#591", company),
        ("two that are left to talk to", "#592", two_critics),
        ("it could be swapped", "#593", swapped),
        ("no way to be sure", "#594", no_way),
        ("the day before, for a wrongdoer too", "#595", day_before),
        ("nothing is surely as good", "#596", as_good),
        ("how alike, and how careful", "#597", degrees),
        ("lent is lent", "#598", lent_part),
        ("the other eleven", "#599", other_eleven),
        ("what becomes of it by itself", "#600", by_itself),
        ("pull the plug", "#601", plug),
        ("nothing to say against it", "#602", unasked_ground),
        ("for whom is it kept", "#603", kept_open),
        ("I might have sold it for more", "#604", might_have),
        ("it did nothing", "#605", did_nothing),
        ("two critics, a little nearer", "#606", last_two),
        ("still the same one", "#607", same_one),
        ("or else", "#608", or_else),
        ("counted twice, and half a ground", "#609", half_ground),
        ("what a wrong leaves behind", "#610", left_behind),
        ("the last of the list", "#611", last_of_list),
        ("who was quicker", "#612", quicker),
        ("why it took so long", "#613", so_long),
        ("settled beforehand", "#614", beforehand),
        ("let go", "#615", let_go),
        ("out of my hand", "#616", out_of_hand),
        ("plain cases, put to the premises", "#618", plain_cases),
        ("what nobody asked", "#619", not_asked_why),
        ("not made to go on", "#620", not_made_to_go_on),
        ("one's own machine", "#621", own_machine),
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

    /// Where two rules clash as written, is it always the same one that is kept to? Then "this one first" says it all, and one order for all may exist. If now the one wins and now the other,
    /// a priority won't do, and a distinction is missing (../../../../docs/patterns.md). A rule here is one sentence: what a result says, yes or no.
    #[test]
    fn of_two_rules_one_always_wins() {
        use super::{tables::*, terms::*};
        type Said = Vec<(Vec<(u32, bool)>, bool)>;
        fn tell(all: Said) -> (usize, usize, Vec<(u32, bool)>) {
            let mut order = Order::default();
            all.iter().for_each(|(says, one)| order.hear(says, *one));
            let (both, circle, always) = order.tell();
            (both.len() + always.len(), always.len(), circle)
        }
        let digits = |mut code: u32, sizes: &[u32]| -> Vec<u8> {
            sizes.iter().map(|n| { let d = code % n; code /= n; d as u8 }).collect()
        };
        let sizes = [5, 6, 3, 3, 3, 2, 2, 2, 2, 2];
        let things: Said = (0..sizes.iter().product())
            .map(|code| digits(code, &sizes))
            .map(|c| Thing { whose: pick(c[0]), how: pick(c[1]), kind: pick(c[2]), act: pick(c[3]), debt: pick(c[4]), last: c[5] == 1, givers_last: c[6] == 1, want: c[7] == 1, spoils: c[8] == 1, busy: c[9] == 1 })
            .filter(thing_fits)
            .map(|t| (thing_table(&t, false), may_have(&t)))
            .collect();
        let sizes = [3, 2, 3, 4, 3, 3, 2, 2, 3, 2, 2, 2, 2, 4];
        let conduct: Said = (0..sizes.iter().product())
            .map(|code| digits(code, &sizes))
            .map(|c| Facts { on: pick(c[0]), guards: c[1] == 1, why: pick(c[2]), is: pick(c[3]), doing: pick(c[4]), stake: [0, 2, 3][c[5] as usize], may_die: c[6] == 1, dies: c[7] == 1, worse: pick(c[8]), told_to_go: c[9] == 1, barred: c[10] == 1, milder: c[11] == 1, clear: c[12] == 1, force: pick(c[13]) })
            .filter(fits)
            .map(|f| (table(&f, false), one_rule(&f)))
            .collect();
        assert_eq!((tell(things), tell(conduct)), ((16, 13, vec![]), (2, 2, vec![]))); // two: a voice got in good faith, for an owner that is silent without it, or that isn't (#455); and a home that a debtor gave away, for one that is without by its wrong, or that isn't (#456)
    }
}
