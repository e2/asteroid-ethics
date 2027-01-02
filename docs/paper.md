# Argumentation Ethics, Mechanized: What Follows, From What, and Against Which Objections

*Draft. Every claim is checked by the code and proofs in this repository; section numbers refer to
justification.md, kernel.md and premises.md. The bibliography's unchecked entries are listed in references.md. A short version for submission is
paper-short.md.*

## Abstract

Hoppe's argumentation ethics claims that whoever argues presupposes self-ownership and the property of
first users, so that any norm denying them is refuted by the act of proposing it. The debate has stalled on
whether such "performative contradictions" are contradictions, whom they bind, and whether they reach beyond
the body. We make the claim exact in a model of robots, their bodies and goods, and give two arguments for it.

The first starts from what it is to claim that a rule is right: the claim is open to criticism. If anyone may
have an objection that nobody else has, it is open only if everyone is heard, so nobody can claim a rule to be
right that lets somebody be silenced, those it favours included. This gives each its body, as a whole, and lets
an attack be resisted until it stops. If what a rule says of an act turns only on what tells against it, whatever one could argue by is
forbidden only for an answer. If besides whoever may begin to argue from a thing may finish, whatever happens, first possession is the only
rule for goods; need, surplus and tenure by the act remain as named rivals. The second argument asks which standards for argument survive being proposed. Among all functions from a
history to the dialogues that count, those that leave their proposer what proposing uses, and start afresh once
their dialogues lapse, give self-ownership and first possession and nothing else; that title lasts follows from
openness.

On force, proportionate defence is the only reading that is both consistent and enforceable while an aggressor
acts; force on a body beyond the act's degree is refuted, and force after the act holds only on a reading the test doesn't
select. Further results settle disputes inside libertarian theory, some against their authors: a forced sale is
refuted at any price, a promise abandons the good and doesn't pass it, limited liability binds creditors and not
victims, a ruling or a majority makes no title. A coordination kernel for robots is proved just in these terms.

The central results are proved in Lean, for any number of robots and, where histories matter, every length; the
extensions are checked exhaustively within stated bounds. Every result is a fact about a rule. The normative
premises are named, with the rival that is left if each goes, in a ledger that maps every result to what it rests
on, and a catalogue maps published objections and replies to the results. Hume's law is met and not escaped.

## 1. Introduction

Argumentation ethics (Hoppe 1988, 1989) is an attempt to ground libertarian rights a priori (here: true in
every model of the premises, which include empirical facts about bodies and rivalrous goods): arguing over
norms is itself an activity with presuppositions, and a norm that contradicts them can't be consistently
proposed. Its critics press four kinds of objection. Some deny that the presupposition is what Hoppe says
(Murphy and Callahan 2006: non-interference is presupposed only during the argument). Some deny the
inference (a performative contradiction is not a logical one). Some say the norm language leaves out
rivals (majorities, welfare rights; Habermas, Apel). Some deny that the argument reaches beyond the body
and the room one stands on.

Prose has not settled these, because each side reads the key terms its own way. We fix the terms in a
model small enough to enumerate and general enough to prove things about, and we ask of every objection
which kind it is (premises.md, strategy.md §2): a different reading of the presupposition (then we test the
reading), a failed inference (then we exhibit a witness or a proof), a missing norm (then we enumerate all
norms the model's language can state: one verdict per resource and history, D3), or a different model (then
we show the result doesn't depend on the details targeted). Questions of metaethics (is and ought; why
justify at all) are outside it.

**Validity.** Throughout, a norm is *valid* if everyone it binds could propose it, after any history, without its forbidding what
that proposing uses. This is equal standing in argument, and it is a normative idea. We don't say that whoever defends an invalid norm contradicts themselves: a master who argues for slavery does nothing its rule forbids. Every result is a fact of that kind about a rule. That a valid norm is justified is one
further premise, the bridge (§9).

**Why argument, and not action.** Gewirth argues from action, which no agent can avoid, so he seems to need
less. He has to show that whoever acts must claim a right, and his critics describe agents that don't: an
egoist that keeps its principle to itself (Kalin, in Regis 1984, pp. 131–141), and an amoralist that only
threatens (Nielsen, pp. 68–70). An argument about norms doesn't meet them, because to propose a norm is to
address it to others, and a proposer has left both positions. Gewirth grants the point about debate himself:
without the claim that reasons support it, arguing about a right would be only "attempts at propagandistic
manipulation" (1979, p. 1147). The cost is scope. The test refutes what is proposed, and an agent that proposes
nothing is judged by the norms that pass, not refuted. Starting from argument also doesn't derive the bridge,
that a justification holds for anyone (§9). Formally little turns on the choice: a dialogue here is a use of
means for a purpose, and the results that only count dialogues hold of purposive acts as well (justification.md §8).

**Fresh start.** One condition does structural work and deserves a name early. Once every dialogue counted
before some round has lapsed, counting starts again from that round as if the history began there: lapsed
claims leave no trace. It is a time-invariance of when counting begins, and it mentions no robot and no
good. Without it, standards that freeze the first dialogue forever pass the test (§3.6). The test itself
asks that the proposer be left what it argues from, alone: covered by the counted dialogues, and no other
robot covered there (exclusivity, R2). "Alone" goes beyond permission: it follows from security, that no one may stop a proposal the rule
permits (R19), where one use stops another (`secure_iff_exclusive`). It is part of the hypothesis, not a consequence of one robot
holding a resource at a time (F4). F4 says who holds a good; two counted dialogues can still cover one
holding, and that conflict is what the rival standards decide. With "alone" dropped, the standard that
counts every dialogue passes and starts afresh, and after a taking it covers taker and holder both
(`covered_admits_every`). "Alone" is the test's demand that some rule survive where the proposer stands, read
with exclusive presuppositions (R2): if each counted dialogue presupposes that what it argues from is its
alone, a rule refuting none of them exists exactly where at most one robot is covered
(`covered_survives_alone` states one direction). So it is a condition on the standard, that no two counted
dialogues conflict, which every dialogue counting breaks (`every_no_verdict`). For a copyable good the
presupposition isn't exclusive, and the exclusive right lapses with it (`rivalry_vs_copies`).

The agents are robots. This is not decoration. Robots differ from humans exactly where objections bite:
they can be copied (intellectual property), reset (identity and memory), paused (lapsing dialogues),
operated before they are autonomous (infants), and owned by others while acting for them (fiduciaries).
And an economy in which robots do most of the work needs norms its agents can check, which motivates the
second half of the project: a coordination kernel whose acts are proved just.

### 1.1 The argument from openness

This is the first of two arguments, and the one that asks least. paper-short.md gives it by itself, and appendix A gives its steps on goods and force in full. The second, the self-application test, is the subject of sections 2 and 3, and what the two share is said at the end.

1. **A claim is open to criticism.** Whoever says that a rule is *right*, and not only that it suits it, makes a claim, and relies on its errors coming to light. We take that to mean that the rule claimed keeps nobody who may have an objection from putting it, whenever it is claimed (R13(a), #202). That is, no act of another's ends the way to object that one has; it doesn't promise a way to whoever has none, which would be against title once every place is owned (`owned_leaves_none`, #402). Somebody may have
   an objection that nobody else has: what was done to it, what it saw, whether it agrees. All of them come out, whatever they are, exactly if everyone is heard (`everyone_needed`). So the master, who may speak, still can't claim that slavery is right. *Who may refuse:* whoever holds that it is enough to answer what
   reaches it, though by that measure to silence everybody makes any claim open, and it can't say that nothing stands against its rule (`anything_ready`, `sure_iff_heard`, #209); and whoever claims only that the rule suits it (`suits_me`). Neither contradicts itself. But whoever answers only what reaches it can't say that it has *found* its rule right: it would say so as well if it weren't, unless it hears everyone (`any_method`, #485). It can guess.
2. **Each has its body.** To be heard is to have some way to object left, whatever others may lawfully do, and the body is in every way (`body_from_openness`, #193). One asleep has no way now, and takes R23 besides. *All of it:* one could object without a second kidney, but nobody can take it without using the body it is in
   (`no_part_alone`, #206). *Now, and not some day:* until an objection is heard, the act goes on whether it is good or not (`same_either_way`), and to be used against one's will is a loss nothing undoes, so the hearing has to come first (`before_use`, #210). *Who may refuse:* whoever holds that a time of service can be paid for. Losing one's voice changes nothing in what one is (`faculty_only`, #208).
3. **An attack may be resisted, until it stops.** Taken without exception, step 2 would shield an attacker too (`defence_clash`, #196). But an attacker can be heard by stopping. What must be left to somebody is some lawful conduct of its own, from now on, under which it is heard: force that ends when the attack does leaves that (`defence_open`), and force that
   goes on whatever its target does doesn't (`late_unheard`). Where every rule leaves somebody without, it yields (`somebody_left`, #198), and nobody is made to go without for what only the other had a part in: not one whose leave still runs, nor one that the other's own act brought to this (`who_goes_without`, #406; `out_when_word_ends`, #550). If neither had a part, title decides, and the first has it, however often a thief sold it on (`first_has_it`, #455). *But an owner has a part as well if it burns its other home while somebody lives in this one, and if it chose to, though that one came in by a wrong (`whoever_chose_goes`, #473):* what counts is whose act, with both there, left one place of two (`you_go_iff`, #462). Where each chose a part in it, there is just one step after which only one can go on (`one_step`, #498), and whoever took it goes, also where the other had wronged it; the wrong is still owed for. But one that knew what was coming, could have given the thing back in time and didn't had a part in it (`goes_back_from`, #407); one that was only careless pays for it, and while its leave runs no more than that (`careless_pays_only`, #411), and one that can wait and lose nothing for good gives back what it borrowed, and may ask for it again (`goes_back_iff`, #408). How much force is a question apart (section 4).
4. **A prohibition needs an answer.** One may be heard and nothing come of it (`heard_unmoved`). But let what a rule says of an act turn only on what tells against the act, and on whether one could object by it (R37). Then a rule that forbade one thing for nothing would forbid every way of objecting (`answers_follow`, #204). So the burden is on whoever forbids. The same is asked of what is done
   to a body (`stopped_iff`, #197). *Who may refuse:* whoever lets something tell for an act as well, and permits just what is needed to object (`only_that`).
5. **Whoever may begin may finish,** whatever happens meanwhile, and till then nobody else may use the thing so as to stop that (R17, R19). Whose a thing is doesn't turn on who is arguing (R23); by what one might not do one gains nothing, and takes nothing from anybody else (R21); and letting go undoes a use (R5). *What merely happens,* want say, doesn't end a use that has begun; what the one in want loses is the same if the use is only about to begin; and by R37 only what tells against an act counts. So it doesn't close the beginning either (`from_going_on`, #283). Then first possession is the only rule (`only_title`, `title_from_grounds`, #279). It covers one's own body too, so nobody may be seized for not serving (`idle_or_not`). None of these premises names an answer, a first user or need. For what is in use already less than R37 is enough, that nobody's *gain* tells for an act (`gain_takes`, #287). Nor does title rest on killing being worse than not saving: which of the two it is turns on whose the bread is (`turns_on_whose`, #286). *This is where the argument for goods is exposed.* One may say that an argument can be finished elsewhere, that arguing yields to want, or that something may tell for an act (`a_reason_for`).

   *How much has to be granted* (#388–#395). Less than it looks. Whoever sends a speaker elsewhere ranks the two by it, and two that are alike never have to give way to each other (#389). For whatever its user can't surely spare, that it may finish follows from steps 2 and 4 (`finish_what_one_needs`). Whoever says that a use ends when its user is put out gains nothing by it there: nobody may lawfully keep, from now on, what another can't be heard without (`no_lawful_keeper`, #448). Of all the ways there are to refuse this step, three are left once steps 2 and 4 are granted: title, need of what can surely be spared, and a rule that keeps only what being heard takes (#393). Need reaches no further than what can be spared (#391). One has to know how long somebody will live, what it may need at worst, and how many may come into its care, and where one of the three isn't known, or enough owners share a store, nothing is surely to spare (`enough_owners`, `others_in_its_care`, #395). *So as a premise this step is needed only against one owner that keeps far more than it could ever need, with all of that known, and may still sell it or give it away.* There need contradicts nothing (`it_stands`). That an owner surely will make no use of it at all nobody can tell while it is there to begin one (#563). *And such a store isn't safe:* some have been lost but for a little, so the loaf that is taken may be the one that its owner would have lived by, however many there are (`no_store_is_enough`, #573). What is left is a thing that somebody will die without, and that surely couldn't have saved its owner (#576). *That is rarer than it looks:* what would save the one may be swapped for what saves the other (`what_saves_you_saves_me`, #593). And nothing that the taker can give for it is surely as good (`what_it_needs_it_cant_match`, #596). So it takes that the owner surely won't see another day, or that it is given everything else there is.

   *The same from the answer that counts.* If the one answer is that somebody would stop a use begun when nothing told against it, and not let go (R35), first possession is the only rule as well (`title_only`, #194), and neither tribute nor forced service is left (`no_tribute`). That needs neither R17 nor R19. It also answers Friedman's rule (1988) that we owe others all our time but for defending the rule; if objecting is exempt too, that rule binds only whoever says that it is done objecting (`only_the_willing`, #278). Openness doesn't choose the answer (#205). It shuts out a mere wish and "not everyone has agreed", which leave nobody a way to object. It stops need at the body, and title at the castaway, who may not be put out where it can't live. Above that floor any answer passes (`floor`).

   *What the answer rests on.* It is close to its conclusion. It can be traded for four conditions that name neither an answer nor a first user (`four_conditions`, #199), and it follows for whoever asks to be let alone with what it has (`let_alone_title`, #262). It doesn't follow from what every claimant has granted, which speaks of bodies and can't tell two rules on goods apart (`silent_on_goods`).

   *The rivals.* Ownership in common with places left free ends what others rightly began whenever somebody comes, or doesn't ask the newcomer (`finish_or_ask`, #312). A cap on what anyone may use falls as others come, and rewards whoever makes more of them (`arrival_lowers`, `heads_pay`, #211). Mended, it is title from an equal start, and that stands: it serves whoever is there and slow, takes from whoever had more in use on the day (`count_takes`, #313), and leaves whoever comes a day after the count with nothing (`by_arrival`, #212).

   *Need* is the strongest. It can be put before first use and not in its place: a rule that treats both alike and settles every case has to come back to who had the thing before (`says_nothing`, `never_alike`, #269). Once somebody has rightly begun, need can't end its use, if whoever may begin to argue from a thing may finish whatever happens (R17, R19) and the verdict doesn't turn on who argues (R23) (`lasts`, `no_matter_what`, #273). What is left is want that is there before anybody has begun: "what nobody has goes to those in want first" meets those conditions (`need_first_meets`). R31 or R27 stands against it, and so does this: it has to ask whether the want came a moment before the taking or a moment after. If that makes no difference, want closes a thing to nobody (`want_never_shuts`, #275), and by R37 it makes none unless "nobody had begun yet" tells against a use (`names_the_moment`, #283). Its defender can say so, and then goes by who began, as first use does. Nor does it help to speak of nature. Whoever was robbed by one that has nothing is as badly off as whoever a drought struck, and as little made good (`adds_nothing`, #289). If no claim ends by another's act, the robbed one has none on strangers (`nobody_gets`, #295), and if like losses count alike, neither has the other. If the robbed one has, robbers get at strangers by way of their victims (`by_way_of`, #293). Steiner (1994: 278) takes the way that is left: for what others do only they answer, and for what nature does all share alike. Nozick's proviso (1974: 178–182) says it so that it speaks of an act, "you leave me worse off than if you had never come", but where there isn't enough for both the owner can say the same (`each_other`, #268). Criticisms.md §7 lists the forms of need that stand.
6. **Title lasts,** if a pause doesn't end a use (R36). Whoever ends another's claim has to be sure that the use is over (#156), and short of its user's word whatever is seen might be a pause (`only_word`, #195). If any pause ended a use, the other's first reply would end the one an argument is made from (`reply_ends`), and if replies are let pass, and other uses are treated as arguing is (R23), none does (`from_replies`, #201). *Who may refuse:*
   whoever holds that an argument can be finished elsewhere, which denies R13(b). *That answer has a price (#263).* Given every time, it lets nobody finish (`never_said`), so it must stop after some number of moves (`must_stop`). And others can't tell whether elsewhere will do: if whoever moves a speaker has to be sure of it, it may do so only by the speaker's word (`by_its_word`), and what one has in its own right and has once said is its own stays so until it lets go (`let_me_have`). That needs neither R13(b) nor R17, R23 or R36. It is said of what one has rightly: a borrower or a thief can't keep a thing by talking on (`one_rule`, #267). Others use a thing meanwhile only by its owner's leave, since it may begin any use of it at any moment (`nothing_meanwhile`, #563).

What nobody claims to be right isn't reached by this: whoever uses a rule and claims nothing for it contradicts nothing (`still_used`), and may be judged by the rules that others can claim. That is no gap for the question whether the model can be denied. To object is to claim, so whoever puts a rival rule for all has granted bodies in putting it (`every_critic`), and whoever claims nothing has put none (`not_a_critic`, #265).

*Why should being able to argue protect at all?* Nozick asks this of every trait (1974: 48–49). Not because it is precious. Whoever claims a rule to be right relies on its errors coming out, and of all lines one alone lets every objection out and protects nobody idly (`only_line`, #277). Nor does it matter how far one mind is above another, by the second route below: a norm that lets somebody be used doesn't bind that one (`no_right_over`), so nobody has a right over anybody that can argue.

For the body there is a second route, which does reach the silent. That one didn't know the law is no excuse, but only where one could have known. So let a norm bind only whom it leaves able to find it out and to check it, whatever others may lawfully do (R38, #213). Then any norm that binds everybody leaves each its body, whichever norm is right (`binds_all`). *Who may refuse:* whoever holds that a norm binds some and leaves the others outside it (`outlaw`), who then do no wrong by resisting; whoever holds that it is enough to be told; whoever counts being kept from what one needs as being made less able (`kept_out`, #243), though then no norm binds two where there is one seat (`one_seat`); and whoever holds that no norm binds anybody, and then has no complaint against being stopped. That there is such a norm isn't proved here, and nobody is given a duty to look for it (`search_unasked`).

*A third route needs no premise of its own.* Let somebody have a claim to some thing, a loaf say, against one that never agreed to it. Whatever is named for that, that she had it first, cared for it, never let it go or would be lost without it, tells for each one's own body too (`one_claim_is_enough`, #553). "She made it" seems to tell for the loaf alone. But whoever has what it makes has its meals, and has made its body out of them (#556). So whoever grants anybody a thing against strangers has granted each its body, and for its own sake. *Who may refuse:* whoever says that nobody has anything against strangers, and then it has no complaint against being robbed. With this route the model doesn't need the second, and R38 is no premise of it any more (#554).

Put on 1260 situations with the rules of force, steps 3 to 6 as first written clashed in 58, and with four repairs in none (#196); the repairs were chosen so that the rules fit.

**The two arguments** agree on the body and on first possession. They aren't independent, since both start from what arguing needs and both use openness. But they are exposed in different places: the first, for goods, in whether an argument may be finished from the thing it was begun from and whether only what tells against an act counts, and the second in what a proposal is said to presuppose (R2, R17) and in the bridge from failing the test to being unjustified (section 9).

## 2. The model

**World.** Robots with bodies and goods, over discrete rounds. A history records who controls each body
and who holds each good in each round (justification.md §2).

**Norms.** A norm says, after every history, who may use each resource: a robot, anyone, or no one. Every
such function is a candidate; at three rounds there are 4^5652.

**Dialogues.** A robot argues from some round, using its body and, under the premise `reliance`, the goods
it holds then. Proposing presupposes that no one else may use these means while the dialogue goes on, that
is, until the robot lets the good go (drops or delivers it); a body is never let go. A robot whose body
another controls can't argue, but the dialogue it could have begun counts: another controls a body only by
force.

**Standards.** Which dialogues count when two conflict: the earlier (answerability), the later, both,
neither, the one a privileged robot takes part in, only actual ones begun last, or every one with shared
means. A norm is refuted if it forbids, at some history, what a counted dialogue presupposes there. The
seven are examples; §3.6 (ledger #32) characterises answerability among all standards.

**The self-application test.** A standard is itself proposed in a dialogue. It passes if the norms
surviving under it guarantee the proposer what proposing presupposes: its body always, the goods it argues
from until it lets them go.

**Evidence.** The model is enumerated in Rust (`ae justify`); its central theorems, and the failure of
every rival, are proved in Lean (`lean/Justify.lean`), including that the executable model equals a closed
form at every length and for any number of robots (`execN_counts_iff`). The Rust reports couple a dialogue's body and good (losing the good loses the body), as a
dialogue is one act; Lean keeps them apart. Rust's split mode has Lean's structure, gives Lean's witnesses,
and is the one compared with Lean; a test checks the coupled model gives the same verdicts and, under
answerability, the same surviving norms (justification.md §4).

## 3. Core results

These results use the self-application test, the second of the two arguments (§1.1). Items here are cited as §3.n. The premise ledger (premises.md §2) numbers results separately, as #n; its
§2.1 maps one onto the other. The section gives what each result says and what it costs; limits, variants and checks stand in the ledger under the numbers given.

1. **Self-ownership.** Under answerability, each body is its robot's, and no other verdict survives, for
   every horizon and any number of robots (`self_ownership`, `passes`).
2. **The rivals fail.** Every rival standard fails the self-application test on a concrete history, and on
   an extension of it of every length (`rivals_every_length`). In particular the standard under which only
   dialogues actually in progress count, the formal content of Murphy and Callahan's objection, fails: a
   proposer is not guaranteed its own body (`actual_fails_every`).
3. **Possession.** Given `reliance`, the good is its first peaceful holder's until it lets it go, and only
   that verdict survives (`counts_iff`, `verdict`). `reliance` is forced for the goods arguing needs: a
   critic who rejects it for room or sustenance can be deprived of them mid-argument, and its standard
   fails the test (`no_reliance_fails`).

   *Having a place.* If title lasts in every room, a robot that has no place when all are taken may argue in none (`tenure_bars`). But whoever comes was somewhere, and whoever is made has a place
   from its maker. So we read universality as asking that nobody be *deprived* of a place to argue (R18), which title already gives (`place_kept`, `all_owned`, #154). The price is that one whose place is
   destroyed by nobody has no claim to another (`ruined`); it may use a room that stands empty only by its owner's leave (`may_not_enter`, #469, #563). A community that won't pay that price can keep one room open to all
   (R18′), and first possession holds in the others (`forum_secure`, `forum_elsewhere`, #62). For what arguing uses up, a reserve does the same (`reserve_iff`, #65).

   *Title without the test.* The test's wording already gives the first holder tenure. There is a route that doesn't start from it. If what nobody has used is open, a permitted use is its user's alone (R19)
   and may go on (R24), a forbidden act changes nothing (R21), and letting go frees the good (R5), then first possession is the only rule (`settled_unique`, #66). R24 follows if proposals count as acts (R17): an
   act takes as long as it takes, and a set time cuts off the longer ones (`acts_iff`, `term_cuts`, #79). What is left is a rule by which a thing is its user's only until an act is over (`per_act_unique`, #83).
   It fails where others can't tell that an act is over (R25, `unseen_title`, #84), and where a use that is over looks like one that is paused (F11, `pause_fixed`, #125), as long as its user could come back to it (`able_iff`, #134). Where the end is plain to
   all it stands, unless an open claim keeps its means (R13(b) with R23, `open_claims_title`, #85).

   *Why the silent keep their things.* Bodies are protected by the need to object to what is done to one (`silent_body_protected`). Goods aren't: from an open room one can object without them (`forum_frees`, #68). What extends security to them
   is that arguing finds out what a rule permits and doesn't change it (R23, `blind_secures`, #70). The rival, that arguing is an activity protected only while it lasts, is one way to make Murphy and Callahan's objection
   precise. For bodies it lets a robot be kept from ever arguing (`never_starts`). For goods it is consistent (`arguing_only_passes`). But it has to say what ends a claim that was put, and each of its three answers costs it something (`three_ways`, #245).
   The shortest reply is "then tell me before you take it": if a leave survives being told, and whoever is told may answer, there is no leave against the silent (`no_secret_leave`, #276).

   *How much one use takes.* A use bars exactly what would stop it (R19, R27, `bars_fixed`, #112). So the wish that others stay out bars nothing; a robot alone in a thing owns the whole exactly when every use by another would stop one
   of its own (`whole_iff`, #112); and a ring keeps out whoever must cross it and gives no title to its inside (`ring_shuts`, `inside_open`). Between its acts the owner may refuse whatever others can't rule out would stop it on its return (`gap_fixed`, #113). As it may begin any use at any moment, that is everything (`nothing_meanwhile`, #563). Its "no" needs no reason.
   An earlier use of part of a thing outlasts a later title to the rest: a path walked before the land was taken stays open to those who walked it (`never_closed`, #80), as Hoppe (2011) says of a village's path.

   *Why what nobody has used is open.* An impartial rule admits all or none to it (`all_or_none`, #92). A presumption of liberty excludes "none" (R26, `open_start_derived`, #95), and follows from publicity that yields only to security (R27)
   for whatever a robot could argue from (`liberty_of_public`, #100). A second ground is that a justified rule has no idle prohibition (R30, `tight_unique`, #109). These are premises, and whoever holds the world to be owned in common
   rejects them. If agreeing itself takes everyone's agreement, that view lets nobody agree (`strict_silent`, #126); with places left free to agree from it is consistent, and one robot that never agrees closes the rest (`one_missing`).
   *What the premises have to carry is little* (#312–#314). A thing is shut to one by what others do with it, and not by what they say about it. Whoever only
   spoke of a thing has every use it had before when another takes it (`word_loses_no_use`), and so can't say what the taking brought it. Whoever is in want can (`word_or_want`).

   *Need.* "The needy first" breaks R25 where need can't be told and is title where need is declared (`need_unseen`, `declare_all`). Where need is plain, R27 or R26 excludes it (`need_refuses`, #126), and the proviso that a taking leave enough with it (`proviso_refuses`, #275).
   Without those there is R31, that a rule look at acts and not at circumstances (#110), or that it makes no difference whether want came just before the taking or just after (`want_never_shuts`, #275).

   *Together.* In one model with bodies, rooms, arguing, gifts, recovery, force against a wrong and the open room, eleven such conditions are consistent, fix who may use each body and each room outside the open one, and none follows
   from the others (`fixed`, `independent`, #71). Loans move no title (`own_stays`, #82), and co-owners hold a thing together against the world (`stranger_barred`, #88).
4. **Far goods.** For goods arguing doesn't need, `reliance` is not forced, and possession follows only if
   one rule must cover every good (uniformity). This confirms, precisely, the objection that the argument
   covers bodies and standing room only. There are two further routes. *Duress:* a threat to a good one holds decides one's answer, so a dialogue relies on every such good (F8 with R10). For humans this depends on what they
   care about; for a robot that holds a good for a principal it is a duty. Given that premise, possession of far goods follows at every length (`duress_forces_reliance`, `verdict`).
   *Use:* a dialogue may presuppose the means it uses, or only that something that would serve is left (R16). By the second reading a robot may be evicted from the room it argues in wherever another is free
   (`need_protects_iff`), so a critic who grants standing room reads by use. But by use every held good that can serve in arguing is protected, needed or not (`use_protects_iff`, `argued_from`). Use follows from publicity (§9), that a justified rule permits
   *every* proposal of it, if proposals are counted as acts (R17, `publicity_by_use`). The case for acts is that a performative contradiction is with the act of proposing: under any coarser count some rule passes that an act of
   proposing it breaks (`coarse_self_violation`). The cost is that a rule which only limits when or where a holder may argue is refuted too (`quiet_hours`). Counted by content, a rule may take everything and leave each robot a cell to argue in (`cell_passes_by_need`).
   Which goods can serve is a question of fact (F9). By need alone the line runs along chains: a good linked to a dialogue's means by needs without substitutes is protected with no further premise (`chain_refutes`), and one no chain
   reaches leaves the test silent (`unreached_silent`). Most goods have substitutes, so dependence can't reach property in general (`AE.Reach`).
5. **Impartiality.** Renaming the robots renames the verdict (`r_rename`), so every norm that agrees with
   the counted dialogues treats robots by what they did, never by who they are (`impartial`). A rule that names a robot disagrees with a counted dialogue somewhere
   (`impartial_fixed`, `discrimination_refuted`); caste, privilege and sovereign rules are refuted with explicit witnesses. So among norms that agree with the counted dialogues, universalisability needs
   no premise of its own.
6. **Answerability, characterised.** A standard is now any function from a history to the dialogues that
   count: no order, no pairwise rule, no neutrality between robots. Two conditions:
   - the self-application test: applied from a proposal on, a standard is the same standard on the
     history from the proposal on;
   - fresh start: once no dialogue counted before some round is in force, what counts from that round on
     is what the standard counts on the history from there.

   Every standard satisfying both covers each point of each history with `r`'s robot, and answerability
   satisfies both (`characterise`, `answerability_axioms`, `answerability_unique`). Neither can
   be dropped: without fresh start, "only the first dialogue counts" passes the test (`fresh_start_needed`); without the test, "no dialogue counts" survives (`test_needed`). Neutrality isn't needed: a privileged robot's standard already fails the test.
   So answerability (R1) is not a separate premise, given the test as formalised: on every history, the first holder's
   dialogue alone covers the good until it lets go (`SelfApplication`). That hypothesis is the
   possession verdict at the first holder, which is what the proposer's dialogue presupposes; the
   theorem shows nothing further is needed, not that the hypothesis is free (justification.md §5). It covers any number of goods (`characteriseS`); for bodies, the counterfactual dialogue R1 counts is part of
   `self_ownership`'s definitions.

   *Need and consent on record (#142).* Let a round record anything, need and agreement included,
   and let an *account* say with which rounds a claim begins and ends. Then the same two conditions leave one verdict for each account
   (`one_each`) and rule out none (`each_meets`): an account on which a claim yields to a taker in need passes as title does (`need_takes`). So first possession is singled out by premises and not by the test: that a claim ends only by its holder's own act
   (R13 with R5), and that whoever has rightly begun a use may finish it (R24), which already keeps need from ending a claim (`need_cuts`, #143; `lasts`, #273). What is left to need is the moment of taking, treated under *Need* above.
7. **Persistence, from openness.** That a dialogue stays in force until its robot lets go (R4) is not
   settled by the test as it stands. With pauses in the model, all 256 local lapse rules pass it, among
   them lapse when the robot stops arguing (Murphy and Callahan's "only while arguing") and lapse when
   another takes the good (possession as title) (`ae justify openness`). Openness is the reading that a
   claim stays open to criticism until withdrawn, and that its proposer answers with the means it argued
   from. With letting go as the withdrawal (R5), the proposer must keep the good until it lets go, and openness and fresh start
   give `r`'s verdict (`openness`, `r4_unique`). As formalised, openness is exclusive cover of the first
   holder until it lets go; the gloss is a reading of that formula. Without it, "in force only where it begins" meets every other condition, and its verdict is
   possession as title (`openness_needed`). Bodies don't need R4: a dialogue that could have begun at each round protects the body then. What
   depends on openness is property in goods over time.

## 4. Force

The rules themselves are in [rules.md](rules.md), one table for everybody and every act. This section says what they rest on.

**Proportion.** Let force come in degrees (nothing, restraint, threat, strike), and let an aggressor be unable to object to force up to its own act's degree. Let one be free to resist being silenced (enforceability). Then proportionate defence is the only standard that passes the test, at any scale of force and for any number of robots (`window`, `proportionate_onlyN`). Forfeiture of all protection fails; no force at all can't be enforced. Excess force on a body is refuted however long the exemption lasts (`excess_fails_lasting`, `excess_fails_settled`), and so is Rothbard's "two teeth for a tooth".

**Why one may resist at all.** Most of it needs no premise made for defence. If a forbidden act changes no permitted use (R21), a victim with no way left but force may use some (`some_force`). The attacker keeps its arguing by stopping, so only its arguing while attacking loses protection (`both_iff`, #160). The degree of the act is a ceiling and not an entitlement: one may take the least that stops it (R29, `need_stops`, #116, #118).

**How far.**
- *Killing* follows for a grave wrong that nothing less stops (`lethal_only`, #162), and only for a wrong that would deprive somebody of arguing, never for goods (`lethal_ceiling`, #164). Whoever seizes another's body leaves it open where that will end, and the doubt is its own (`open_only`, #166).
- *Kinds of loss.* Force may take no kind that counts and that the wrong, or the danger, wouldn't cause (`proportion`, #167). A thief may be held and not maimed.
- *Loss from what?* What force takes is what one would have had without the forbidden act that is being stopped (#236, #237). So a starving one may be kept from another's bread, which puts it back where it would have been (`put_back`), and may not be shot for it (`shot`). *That is so of whoever is told to leave off:* whoever would die of being told to go isn't put out, unless somebody else couldn't be heard if it stayed (`put_out_heard`, #341). Whoever tells the loss with the wrong already done contradicts nothing, but lets a wrong get its doer a protection it hadn't before (`got_by_wrong`). The price of our measure is that somebody may starve beside a full store.
- *Those with no choice.* A danger that has done nothing itself, an infant or a body that a fault drives, may be held by the least that works and never killed, at the price of its victims where that isn't enough (`blameless_only`, `price`, #163). Whoever acts by a mistake, or was threatened into it, may be stopped (`own_act_and_not_blame`, #480).
- *Others.* Whoever acts at the cost of somebody with no part in it must be sure to leave it no worse off than the attack would (`must_be_sure`, #174). So an attacker in a crowd may often not be shot at. People can agree beforehand to take such a risk for each other.

**In doubt** a defender may take up to the least known to be enough; otherwise a milder option rules out a stronger one only if it does as well in every way things may be (`sure_rules_out`, `never_undefended`, #171). It is judged by what could be told at the time (`doubt_widens`).

**Threats.** A threat may be answered with a threat, never with a first strike (`threat_answer`), and against a robot that has done nothing no force survives, whatever it could do (`capability_refuted`). If whoever stands down when asked is to be safe, and nobody is to be left helpless, one rule is left: strike only one that is armed, was asked, didn't stand down, and can't be stopped by less (`stand_down_only`, #146). We add an exception where waiting for the answer would clearly cost a life (`hurry_only`, #150). A threat to take a life later is no ground to strike (`later_isnt_now`); its author may be held while it is open that it will carry it out (`held_while_open`, #176).

**After the act.** Kinsella's estoppel (1992, 1996b, 1997) licenses proportionate force after the act has ended. His argument has the form of our test, was there long before it, and agrees with it on defence, on proportion and on who may be met with force. Whether it holds here turns on how long the exemption lasts, and the test alone doesn't say:

| The exemption lasts | Passes besides defence | Refuted |
|---|---|---|
| while the aggressor acts (R7) | nothing (`now_unique`) | force after the act (`estoppel_fails_now`), compensation |
| for its goods up to the damage (R7″) | compensation | a surcharge, force on the body after the act |
| until it settles (R7‴) | holding it (`settled_not_unique`; the cap at restraint is part of the reading, `cap_not_selected`) | a later strike |
| for good (R7′) | estoppel (`lasting_not_unique`), an outlaw rule (`outlaw_lasting`) | force beyond the act's degree |

What would select the last is the premise that an act states its author's view and binds it later. The model takes it as a reading. One claim about action decides the other way: if force against an act falls first on the act, and only what goes beyond it on the rest of the body (F10), late force and late restraint take what isn't the act (`lasting_spills`, `restraint_spills`, #94). The road from objections gives the same limit in time (#196). Where readings differ over the answer to what each counts as an aggression, the aggressor bears it, up to restraint until settlement or liability for the damage (R15, #53, #179).

**Holding.** While it is open whether an attack on a life is over, holding its doer is still defence, whatever the duration (`hold_only`, #169). The doubt must be one that the holders can't settle (`nobody_looks`), and they have to see that the hold ends in time (`in_time`, #173). It ends too when nobody looks after whoever is held, and when its victim lets it go and everybody in danger is warned (#135, #373).

**What is owed.** The victim's loss, told by leaving the taking out of the record: the thing with its growth (`fruits_return`) and a like use for as long as it was withheld (`rounds_kept`, #115). Where the loss hangs on choices never made, only what is lost in every course may be taken (`certain`); more takes the wrongdoer's consent, which it has a reason to give as far as closing the matter is worth something to it (`agrees_upto`, #120). On every other rule somebody who did no wrong bears part of the loss, or somebody gains by it (`falls_on_doer`, `else_innocent`, `else_gain`, #124). Harm to a body can't be answered from the wrongdoer's body once the act is over (`no_body_answer`, #119); what nothing gives back has no certain price (`no_price`), so for the life itself nothing is owed. What the blow took is owed for, as if its victim had lived: the care that would have stood in for it, round by round, until the victim would surely be gone (`more_never_less`, `never_short`, #399).

**Do the rules fit together?** They come to six questions (#177, #396). Is there something to stop, or to save? Is that sure, or, for a hold, is the doubt of the other's own making? Does the act take no more than it saves? Does nothing milder do as well? Is nobody uninvolved left worse off? And where it takes most, is that for a wrong of the other's own, or for a last step that it chose and that left room for only one? Written one by one, nine pairs of the rules clashed, in 17 of 576 cases, and three repairs end that (`clear_clash`, `own_clash`, `hold_clash`); none of the questions is idle (`none_idle`). Title, uses in the meantime, claims, answers and force hold together in one model (#117) once a debtor gives way until the claim is used up (`debtor_waits`). Each wrong is answered once (`never_over`, #114), and where each side claims to answer the act before, the verdicts alternate, so a feud has a first wrongdoer (`feud`).

**Left to convention.** Whether a lasting exemption is against anyone or the victim only (Rothbard; Dominiak, Wysocki and Wójtowicz 2023 argue for anyone), and whether an aggression's degree may count its consequences (`ae justify strangers`, `ae justify consequences`; open questions 011 and 012). While the act lasts anyone may stop it, since otherwise an aggression on a robot that can't answer couldn't be stopped.

## 5. Contracts

- **Delivery and promises.** A delivered gift passes title; title by declaration and voluntary slavery are refuted. A promise of a future good is refuted as a source of title, also under the title-transfer
  reading of Rothbard (1982) and Kinsella (2003) where letting go is taken physically: read as letting go when due, a promise abandons the good, so the promisee gets it only by taking it up first. A
  contract binds through what was delivered and retained, never through a claim on what the promisor still holds.
- **What the test leaves to convention.** Whether title in a sale passes on delivery or on payment; whether a gift obtained by a false statement lets go; whether consent can give away sustenance (the body can never be given); whether a gift
  needs acceptance; whether dropping a good one worked on lets it go. Both readings pass in each case, *as far as that test goes*. Deception uses none of the giver's means, so by the test fraud is implicit theft (Rothbard 1982; Kinsella
  2003) only if the parties read consent as informed; then the giver may take its good back, and nothing more. *The later premises decide what the test leaves open.* What was handed over in an exchange goes back if what it was for didn't come, unless it was said to pass at once, which excuses a late price and not a lie (#367, #368). A later buyer that paid keeps what its owner let be seen as sold (#383).
- **Conventions together.** Ten of the conventions, put on one history in all 1024 combinations, show three faults, and three repairs end them (`ae justify together`, #153). Later premises answer ten of the fifteen, and give the other five an answer where nothing was said (#384).
- **Without a contract.** Strangers owe each other the core all the same: no force on whoever may argue, respect for holdings, repair of certain losses. Property can't begin with a contract, since a contract
  hands over what its giver owns (`contract_needs_owner`, #146). Nor does anyone owe anything over what it had no part in, by an act, its word or a thing it keeps (R31, #155); and for a wrong that another does with that thing only if it saw it coming and helped it on, or had taken it on (#370 (3)). So nobody owes for a disaster,
  a duty of everyone to answer wrongs has to be agreed to (`everyone_fails`), and neglect counts only when it is wilful and one had a part (`neglect_only`).
- **Aboard another's ship.** Someone there by the owner's act or leave may be put out only where it can live, unless it is a danger (`put_out_only`, #157). Once its leave is over it gives way if its host would die otherwise and it isn't enough to stop giving, unless its host's own act brought it to this (`out_when_word_ends`, #410, #550). Whoever came in without leave, by its own act, another's or a wave (#288), is another matter, and here our rules contradicted
  each other twice: an empty room might be used by whoever gives way when the owner comes (#113, until #563), a castaway that would die outside can't be made to give way (#157), so it might not enter, and would die for the sake of nobody (`circle`, #246). One of four rules had to go (`each_breaks_one`). We first let go
  the one that protects whoever came without leave: it might be put out if that surely left it no worse than if it had never come (`put_back_the_same`). That clashes with being heard whatever others may do (`clash`, #341). Dying can't count as a way to be heard, or no force would silence anybody (`always_a_way`), and by the measure "no worse than without coming" whoever was rescued from death might be enslaved (`as_good_as_dead`).
  So it is put out to die only where somebody else couldn't be heard if it stayed (`put_out_heard`). And it may not come in without leave, however it lost its own (`may_not_enter`, `past_is_silent`, #469); nor may one that could go again (#563). Whoever is inside all the same owes for its stay, and goes as soon as it can live elsewhere. The owner needn't supply it: one may stop giving, and may not take away what is there (`stop_giving`, #349). Bread and doors stay their owner's: whoever is told to leave off has what doing nothing would leave it, and whoever is told to go hasn't (`leave_off`).
  *The price:* an owner may be shut out of its own room, and never be paid; and whoever got in lives where one at the door may die.
- **Harm that nobody answers for.** A storm, a wild animal, a robot that destroyed itself and left nothing, a drone whose guardian died: for whoever they harm they are one case (`adds_nothing`, #289). (A guardian that *left* its drone owes for it until somebody takes it in, `answers_on`, #414.) Nature can be thought of as a wrongdoer that never had anything. It has no estate, or whoever it harmed would come first at everything nobody has, and nothing would be open (`natures_estate`). One maxim then says of floods and thieves alike that only a permitted act changes whose a thing is (`only_rightful`).
  *What one could foresee* bears on neglect and on whom force may be used against, and not on what one owes for what one did to another's things (`dull_goes_free`, #290). Wits needn't be measured for it: whoever can argue can be told (`told_can_tell`). For what an act on one's own things does by way of nature, one answers only if that could be told. Nobody is at fault for a danger left unguarded where there are more than one can guard (`more_than_one_can`).
- **Harm that no one act makes.** A thousand small fires make somebody ill, and none of them does. To leave
  out one act at a time finds nobody (`leave_one_out`; Parfit 1984: §26), so an act counts as having a part
  if with some of the others it brings the harm: that is, stops a use that somebody had (so whoever finds
  every place taken can't hold it against the owners together, `no_part_in_what_nobody_had`, #426). If each may be lit only as long as the harm still doesn't
  come, those that are lit never make it (`never_reached`), and each of the others would have
  (`brings_it`). So it is they who have to stop, and who owe if they could tell (#297). Rothbard came to the same rule
  by another road: the first to foul empty air has homesteaded that much (1982b: 145–148). The price
  is that the early may burn and the late may not. Fish in a lake that nobody has go the same way (#302):
  in none of 3456 lakes does this rule let latecomers empty it. What merely reaches another and stops
  nothing needs no leave, or nobody could speak to a stranger (`nobody_may_speak`, #300).
- **Votes.** Somebody agreed to go by the vote and is always outvoted. If it may leave, it never loses more
  in all than leaving costs (`never_more`), and that much can always be taken from it (`but_that_much`). So
  the right to go is worth as much as going is cheap, and a bound agreed beforehand does the rest
  (`with_a_bound`, #306).
- **Born with nothing.** Whoever was made in another's room owes nothing for a stay it had no way to end
  (`owes_nothing`), and may stay until it can live elsewhere, or go (`stay_or_go`, #308). It has no claim to be
  fed but on its maker. That is a price.
- **Minds made to agree.** Their assent shows nothing (`assent_shows_nothing`), and one that can't refuse has agreed to
  nothing (`built_to_say_yes`, #309). A maker that locks its robots against question can't hold them to its orders,
  and they stay bound by the ban on attack (`whose_lock`, #311).
- **Finders.** To have found a thing isn't to have used it. "First to tell has it" contradicts nothing; it closes
  what nobody uses (`one_look`, #310), and can't say what another's taking brings it (#314).
- **Necessity.** A robot that never held sustenance has no claim to another's, whether the other holds
  the last unit or a surplus (`never_held`). The one reading that would give it one, that withholding the means to argue
  prevents an argument as force does, fails the self-application test at any length and for any number of robots and units, unless need yields to possession, and then the reading adds nothing
  (`omission_dilemma`, `guaranteed_excludes`). *On Gewirth's side,* rights rest on need, and where units are substitutes need asks only for some unit. So read,
  a duty to give from a surplus can be met after every history exactly when there are at least as many units as
  robots (`some_unit_iff`). The price is lasting title to any of the units: whichever one a rule calls the holder's,
  the needy robot may take that one, and the rule must then move it, though its owner let nothing go
  (`no_lasting_title`). So, in the model, Gewirth's surplus and the bulk of the holder's property can't be told apart in advance. That is proved for two units, and for claims met by a unit already held; a social minimum provided otherwise isn't covered.
- **Body parts and labour.** Taking out a part arguing doesn't need (a kidney) uses the body, so self-ownership
  forbids it with no premise about goods; a part already out is a far good (§3.4, ledger #4). Working on a good uses it, so a labour theory of acquisition adds nothing to first
  possession.
- **Joint ownership.** Two robots that agree to own a good jointly gain no joint title under the test: the
  holder can argue from it anew, as with a binding promise. What they can share is use by delivery.
- **Burdens and forced sales.** If an act that
  leaves another's body unable to argue uses that body (R14), a burden can't be imposed without consent and may be returned to its
  imposer (`consent_test`, `consent_enf`). A taking paid for is refuted, whatever the price: under R5 a holder lets a good go only
  by dropping or delivering it. So a price for non-users instead of a veto (Steiner's equal shares,
  a rent on held land) needs R5 rejected.

## 6. Institutions

- **Disputes and rulings.** The possessor keeps a contested good: a contest is a claim, and acting
  on it is force whose burden of proof is the claimant's. A buyer in good faith gets nothing from a thief. A registry records title and can't make it, and neither can an arbiter's ruling or a majority's
  vote, for held goods or unowned ones. This answers the discourse-ethical route to democracy for
  property. Arbitration binds by escrow and delivery, and its rulings find facts.
- **Evidence.** To show whose a thing is, a shared ledger needs first uses, and each letting go signed by whoever did it (`signed_enough`, #158). If nobody can sign in another's name, no number of liars moves what is somebody's (`lies_move_nothing`, #159).
  Witnesses that go by one source count as one (`known_iff`, #172), and no entry tells an owner from a thief with its key (`key_only`, #175). A claim outlasts whatever others do, but nobody without a part in it has to keep evidence for it (`outlasts`, `freeze`, #170). Where a wrong destroyed the evidence of
  what was lost, we take the victim's word as far as others can't rule it out, since the wrongdoer made the doubt.
- **Debts.** A debtor can't put its goods out of reach by passing them on (`passes_least`, `never_lost`, #129). Claims on too few goods are met in the order they arose (`turn_unique`, #136), but one in danger by the debtor's wrong goes first where that costs the older claim's owner nothing (`no_idle_turn`, #382). A debtor is left what it needs so as to live and be heard, once and not against each creditor (#326, #337); but where a victim is in want by that very wrong, and one of the two has to go without, it is the debtor (`doer_goes_without`, #337). That reaches its last home too, since otherwise to burn another's home would be a better shelter than to steal it (`no_shelter`, #456), and neither its body nor what is there for its drone (#339). What it gives away takes the claim along as far as the creditor could have reached it before (`as_far_as_before`, #345 (2)), in the combined model too (`reach_kept`, #348). The victim's word on what a harm was worth has no ceiling (`no_ceiling`, #178);
  its word on what hurt and when has one, the cost of relief (`word_bounded`), so we take the second.
- **Threats.** A robot threatened into a wrong did it by an act of its own, and its victim had no part in any of it. So the one that threatened owes the whole; the hand owes what that one can't pay, and has it back from it (`then_the_hand`, #478). The victim may take its good back from the hand. Exactly the threats to do what one may not do void a handing over, so "or I won't deal with you" voids nothing (`void_only`, #176).
- **One that can't be asked.** An unconscious person may be pulled out of the water where that leaves it no worse off than being left alone, however things may be, by the least that does, for its own sake and not against its word (`unasked_only`, `own_sake`, #181). Nobody has to help.
  A clear "no" binds (`answer_ends`, #186). An unclear one is no bar, but wherever it may be one's word the danger must be there (`cry_iff`).
- **Robot, drone or good.** Whether a thing can argue as it is, and whether it may some day, leave three kinds (`only_three`, #188), and no rule does with two (`two_fail`). A child is a drone: its word binds nobody, and its guardian decides and answers for what it does (robbed of it without a fault it doesn't, `robbed_owes_nothing`, #422, #430)
  (`falls_on_guardian`). The guardian may choose whatever doesn't risk a lasting loss for nothing (`keeper_only`, #187), and others may step in exactly where it chooses otherwise (`step_in_iff`). Nor may it keep them from bringing the drone to arguing where that surely costs it nothing: "later" harms on no single day, and may last
  for ever (`put_off`, `may_not_bar`, #274). Guardianship is taken on, and a breach ends it, by a reading (`willing`, `rescuer`). What a breach owes, into the drone's trust, is the least for which somebody accepts it (`least_ask`, #189). Whoever sent a drone is stopped before the drone is harmed (`order_only`, #190), as far as that one may be
  (`way_left`, #250). A drone may be held on a doubt, as a rolling car may, and is never killed (`drone_never_killed`).
- **Mere danger.** To stop what may harm only once that is sure is to wait for the harm (`sure_waits`); to go by any doubt stops everything (`any_doubt_stops_all`, #182). We let the doubt fall where it can be made good: a danger may be stopped by what
  can be undone, at the cost of the one who stops it, for those that didn't agree to it (`stop_only`). Whoever keeps a danger that is no less can't object (`conduct_iff`, #184), and where all put the like on each other nobody may be stopped for it (`all_alike`). Nobody is held for being thought dangerous.
- **All of it in one table.** The contradiction over the empty room had stood since #237, since each joint check asked only some of the rules. So every rule on what may be done to somebody, or to a thing, is now written once and asked of every case, 14,336 by now ([rules.md](rules.md), #248). That showed one more clash,
  and left one measure: however things may be, an act takes no more than it saves. So where only goods are at stake it has to be sure that the other loses nothing that counts (`goods_alone`), and one way things may be is enough to bar it (`may_bars`). In each case some rule speaks, and no two disagree. Where an act touches several, "would nothing milder do?" is asked of the whole choice (`some_choice`, #249).
  That the rules can stand together doesn't show that they are right.
- **Dead ends.** A step that surely ends in breaking one's own norm breaks it already, and a duty asks no more than one can do; so none of the rules leads to where every act is wrong (`way_on`, #253). What only *may* end so is no breach, or anybody could bar an act by threatening to spoil it (`veto`).
- **Alliances.** Alone, all fall to whoever is stronger than each (`one_by_one`, #261). A power over all can send no more than an alliance to which all come (`no_stronger`), and a deposit makes them come (`deposit_brings`). Must one alliance win, as Nozick thinks (1974: 15–17)? If they fight over members, yes (`winner_takes`, #266). If they only keep attackers off, any that is large enough is steady (`enough_is_enough`).
  Which of the two holds isn't shown.
- **Firms and orders.** Limited liability is a credit term toward creditors and refuted toward victims, where it would
  make taking pass title. An owner never answers for its robot's unordered act; the author of an order
  answers under the reading that an order carried out is its act, and so does whoever hires or incites: everyone that chose a loss owes the whole, and the victim has it once (`each_whole`, `both_cover`, #180). A robot acting for an owner keeps its autonomy: its instructions are proposals. A deal that it makes in the owner's name binds the owner as far as others were shown that it might make it, whatever it was told in private (#358), and beyond that passes nothing.

## 7. A just kernel for robots

The second model (kernel.md) is an engine in which functional and dysfunctional robots coordinate under a
kernel of rules the first model justifies. Survival turned out to be the wrong criterion: a community
survives under a rule the first model refutes on every reading but one (a surcharge, consistent only under the lasting exemption) and may die under just ones. The kernel is
instead judged by justice at every step: force only on proof, proportionate force, and claims with living
holders. These are proved in Lean for an abstract enforcement step at every length (`e1`, `e2`, `e3`): the object
proved is any step that respects the engine's response table, not the Rust engine itself, which is checked
to take such steps on every state reachable within three rounds. A fourth property, restitution and no more
(E4), is checked only; it rejects a surcharge, which the community survives. A fifth, also checked only
(E5, `cargo test --test justice`): a unit whose only wrong is an honest mistake is neither removed nor
disabled for it, and the mistake is repaid; what it believed doesn't change what it owes. A killer is held, which is less
than the kill's degree; it is defence in the round after the kill, and holding it longer rests on restraint until settlement
(R7‴, section 4). The kernel's record also rests on proposals being transparent: a robot sees what
an item does before it accepts. A dysfunctional robot that disguises a harmful item defeats that
evaluation. If the disguise is speech, most scenarios fail. If it is its author's act, as under duress,
the deceiver is stopped and what can be undone is restored. Then failures remain only where one message
disabled or destroyed every defender at once. Staged adoption, where one robot adopts a new item and the
others wait a round, cuts those to 3.14% at h=3; it does little when nobody answers for the disguise
(kernel.md §9.12).

Four further studies bear on deterrence and authority (kernel.md §9.3, §11):
- Striking units seen arming, instead of asking them to stand down, costs nothing where nobody errs. With
  one honest mistake it fails in 12.69% of scenarios.
- Burdens, imposed or spreading, make nothing fail. The kernel counts lives and just treatment, not lost
  dialogue. Graded by consequence, the contact reading gives the same report as the instrument reading,
  scenario for scenario, so for burdens the two premises (C11, R14) are one.
- Failure grows from the first act the record misses. With a tenth missed, 0.48–1.91% of an aggressor's
  strategies go free.
- A D that chooses, weighing gain against the cost of acting, is deterred under the just response exactly
  when its chance of going free is below that cost relative to its gain. A loss beyond return also
  deters, and under liability (R7″) it needn't be a surcharge: a taker owes what finding the thing surely cost, and what fetching it cost if it refused
  (#439, #289), which deters a D that acts for free once it exceeds p/(1−p) of the gain (0.5–1.9% with a tenth missed).
  Beyond the damage a loss is a surcharge, which only the lasting exemption permits. A D with nothing to pay
  is left to certainty, and to what others ask for before they deal with it (#53). To hold it until it settles (#52) needs a reading that we haven't adopted (#169).

Two more concern the limits of defence (kernel.md §9.6, §9.13):
- A unit that stopped another on evidence it can no longer prove lets it go. Innocents still stopped at
  the end fall from 3.00% to 0.17% of scenarios where violence is observed, and from 11.69% to 0.60%
  where observation is private. Missed aggressors don't change: revision repairs harm to innocents, not
  what the record never saw.
- An aggressor that grows by taking what others hold is stopped in every scenario, if all units answer at
  once, exactly when it starts no more than two below their joint strength. Each taking moves the margin by
  two. Each round of delay costs two more, and defence by the victim alone loses to any aggressor stronger
  than one unit. That is for one that only takes. One that has killed and is let go faces one defender less, and must
  start two lower to be stopped for sure. So the assumptions that force works and that aggressors are few are one condition: the
  defenders together outweigh the aggressor by more than it can take before they answer. Lean proves the
  threshold for any strengths and any delay (`AE.Dominance`). Anyone may defend
  (section 4), and that is what keeps it.

## 8. Earlier replies, made exact

The model builds on those who defended argumentation ethics before it, confirming what they argued and naming the premises their arguments rest on. literature.md takes each claim by itself, with its page.

**Defenders.** *Eabrasu* (2009) replies to Terrell (2000), Godefridi (2004) and Murphy and Callahan (2006). Each reply holds in the model, on a premise he doesn't name: that absent persons are covered, on R1 and R4; that the argument is logic and not faith, on R1–R3; and the slave who argues, on a reading of duress (ledger #25). His point that universality and the criterion of membership are separate questions is confirmed: a norm that treats one robot worse than another in the same position is refuted, since the verdict commutes with every renaming (`impartial`).
*Van Dun* (2009) lists the alternatives to self-ownership two arguers might consider and finds only self-ownership "argumentatively robust". The model makes his list exhaustive and the conclusion a theorem. It parts with him on outlaws: to forfeit all protection fails the test.

*Slenzok* (2022, 2026) gives a full recent defence, and this model owes several of its questions to it. He grounds argumentation ethics in Apel's indefinite community of arguers, which is what the model calls R1. Consistency alone, he notes, would allow one person to own all mankind, and the universal community forbids it (2022, p. 59); the model bears this out ("sovereign", ledger #23). His ventilator example comes back as a result: when withholding counts as prevention, no norm survives (ledger #26).
His 2026 chapter removes a circle: he defines freedom and aggression without property rights and shows separately that the libertarian ones qualify. The model has the same order. He marks one step as needing more work, that libertarian rules are the only ones free of conflict, and his route can be tested (ledger #61). For bodies it succeeds, with three robots or more. For goods three conditions complete it: a free good may be taken up, a holder may go on holding, and no claim ends by another's act, after wrongs too (`closed_differs`). With them first possession is the only law, for one good, after every history (`law_unique`). The formal notion of conflict is the model's, and he may mean another.

*Kinsella's* defence of estoppel against the time objection (1997), that responsibility for an act stays imputed, is the lasting exemption argued for (§4). *Dominiak* (2023) puts the contradiction in Hohfeld's terms: arguing presupposes the proponent's duty not to interfere. The duty follows only if the "ought" is moral, which is the model's bridge (§9). *Theodoro* (2026) steps from the body to external goods by uniformity (ledger #4), a premise the model names separately and traces to use (R16).

*Kheir* (2023) states the use–ownership gap most sharply: a right to use that lapses when possession does meets every condition Hoppe and Kinsella name. In the model that rule is one reading of letting go. With release (R5) and openness, a holder keeps a good until it lets go (§3.7, ledger #33), so the gap is exactly R5. He bridges it through arbitration, which he argues presupposes that future use can be controlled.

**Gewirth and Kant** were read for a contradiction that would rule them out, and neither falls to one.
*Gewirth* agrees on the body. His duty to rescue "at no comparable cost" (1978: 217–230) is consistent (`it_holds`, ledger #214). It is strained where the cost is counted: each time anew, it takes everything in the end; in all, it is due to one and not to the next in the same need (`each_or_all`, `next_one`). Openness doesn't decide between his rule and ours (`both_pass`). R31 does (`acts_decide`).
*Kant* (1797) holds that one will alone binds nobody else, that a first possessor is wronged if disturbed before there is a state, and that wills are united only in one. Those can't all be true where there is no state (`one_will`, #216). He mends it by the idea of a will that is to be united, and then his law of goods is first possession until all agree (`idea_binds`). The two part on joining a state, which asks for one state of all, or, if any will do, for nothing, since each may be its own (`one_state`, `own_state`, #217); on taxes for the poor, where one is bound whatever it says and so not by its word (`no_way_out`); and on punishment (#218), which is consistent as a principle of its own, and which openness excludes on a body, as nothing its target does from then on would end the force (`late_unheard`).

**Forfeiture, put as strongly as it goes** (ledger #220). That the wrongdoer can't object, that it condemns its own act, that it agreed by its deed, that it is tried first: none of these gives force on a body after the act by itself. What is left is an exception to being heard, for wrongdoers. A rule mustn't say itself who they are, or it could name its critics (`sealed`), and on a doubt the exception reaches the innocent (`innocent_too`). With the wrong fixed beforehand and sure, it is consistent (`exception_stands`). So we don't claim that forfeiture contradicts itself. The two sides differ on one case, whoever attacked and has stopped (`one_case`). The price of ours is that the quick go unstopped (`quick_unstopped`): against them there remain a debt, a hold while the danger is open, and that others needn't deal with them (#221).

**Old wrongs** (ledger #222, #223, #226, #230). Most land was seized at some time. Such wrongs don't lapse here: silence over a taking passes title only with the taking's help, so if a wrong settles nothing, it passes none (`only_word`). Silence lowers what is owed (`word_saves`), and time takes away proof (`stays_unshown`). Whoever takes a thing back has to be sure of not taking it from its owner, so a group may exactly if the owner is surely in it (`who_may_reclaim`), and fewer may as time goes on (`time_narrows`). A holder with no part in the wrong goes on meanwhile (`all_idle`). So the rule neither condemns the titles of today nor calls their origin right. Its price is that a people that surely was robbed gets nothing if it can't show its heirs. Waldron (1992) argues that circumstances may make a wrongful holding rightful. With the taking left out the verdict is the same (`as_a_stranger`), so the dispute is over need (§1.1), and that such claims fade, over what the taking itself brought about (`fading`, #232).
His water hole is the best case for need we know: one source, enough for all, a drought nobody made. Most replies to need fail there (`only_one`). A loss from a drought is nobody's act, and moving it to somebody else is one, so whoever moves it has to make it good (`must_repay`, #239), and need gets at most a loan by force (`only_a_loan`). A title that yields in want from the start escapes that, once it has four additions (#240), and gives up that a use rightly begun may be finished (#273).

**Critics.** *Stayton* (2025) argues a double bind: a weak universalisation principle doesn't yield unconditional norms, and a strong one leaves "justification is argumentative" unsupported. The strong principle is R1, which the model derives among all standards for goods (ledger #32); the other premise is the bridge, which it states and doesn't derive.
*Ashbach* (2021) charges the theory with assuming property is all-or-nothing. The model's self-ownership excludes other robots and says nothing about how a robot uses its own body, so duties on one's own use are outside it and not refuted, while giving a body to God or the community is refuted (ledger #2, #13). A right split by kind of use is beyond what the model can state (D3).
*Frederick* (2013) shows that the conclusion is conditional on someone arguing and covers participants; R1's counterfactual clause closes both gaps, as a named premise. *Brennan* (2013) objects that proposing presupposes only liberties; a norm of liberties alone leaves each body to anyone and fails the test (ledger #2). *Young's* (2015) controlling shares are refuted for any shares (ledger #1).
*Wollen's* (2022) conjoined twins, who share one heart, break the assumption that each argues with its own body (F1). Relaxed for one shared part, the test agrees with him if each twin presupposes exclusive use. The criterion that decides copies picks the other reading, that each presupposes only use: then joint use passes, and neither may stop the heart alone (ledger #60, `AE.Shares`, `AE.SharesTime`).

## 9. What is not shown

- **How near it is to a priori.** a-priori.md sorts every premise by who can refuse it. Whoever claims that any norm is right for all has granted what gives each its body. For goods more is needed, each piece of which can be refused without contradiction. So the model isn't a priori as it stands: nearly for bodies, and for goods under named conditions.
- **Fit.** Whether dialogues as modelled are argumentation. The model can only show that results don't depend on the details a critic targets. Which results depend on which robot-specific idealisation (resets, principals, a shared record, transparent proposals) is listed in justification.md §11; the core cites none of them.
- **Who may argue.** A body is somebody's if somebody who, for all others can tell, may argue one day never argues without it (#144, #145). One known never to argue isn't covered, a human no more than an animal (`never_good`); "may one day" means: let be, and cared for; what somebody could build into an animal or a machine doesn't count until it is there and works (`nobody_was_kept`, #600; `category_changes`). To end the ability to argue for good is to kill, and the killer gets nothing by it (`barred_no_gain`, #148), unless it killed in defence (#377). Whoever acts against another has to be sure, in every way things may be for all others can tell, unless the other made the doubt by its own wrong (`one_standard`, #156) or is only pausing at what isn't its own; no degree short of that will do (`degree_fails`).
- **Readings.** Prevention, duress, letting go, fresh start and openness are readings of the presupposition, stated as premises (premises.md). So are publicity's yielding only to security (R27), what must be taken to stop an act (R29), that a rule has no idle prohibition (R30), and that it looks at acts and not at circumstances (R31). The model shows what follows from each, not which is the concept of arguing.
- **Verdicts many will find wrong.** An intuition about a case tells against the premises that give its verdict, taken together (`tells_against`, #165), and we hold those that help us and those that don't to one standard (criticisms.md §9). Five count against the model: that a conscious human who surely will never argue may be owned (whoever isn't shown to be unable, by trying every known way of arguing, is protected, `one_way_untried`, #441, and whoever looks like someone found to argue in any case, `precedent_only`, #168); that a castaway has no claim to a place (it may use an empty one, and isn't put out of it to die); that somebody may starve beside a full store; that pain nothing would have relieved is owed nothing, and a death no more than the care for what the blow took; and that a guardian may kill those who would save themselves by killing a blameless danger.
- **How bad it may get.** Small worlds were followed through every permitted course (#329, #330, #338). Whoever has a place that lasts, and keeps it, lives, whatever the others do, walled in or in debt. One that comes with nothing may die though nobody does wrong (`idle_is_lawful`), and it may do so beside open land, if what lies between is another's. So "there is open land" is no reply to it. If one's own place fails, the way one came by, as long as one hasn't given it up, leads out (`way_back`). How many survive isn't a measure that arguing supplies (`replaced_counts_alike`, #331): this says what the rule costs, and ranks no rules.
- **Where we chose.** Six rivals stand beside the model at the same standard, and in none of the six is either side refuted (#240–#245, #397, #398).

  | The rival | What it costs | What ours costs |
  |---|---|---|
  | whoever *acts* is nobody's good | as stated, a wolf may never be killed (`wolf`) and no animal used (`no_leave_no_use`); mended, a second class of protected beings | a conscious human who surely never will argue may be owned (`part_only_never`) |
  | title that yields in want | an order among those in want (`one_may`), which owner is asked, need without fault, no killing over bread (`over_bread`); a use rightly begun ends though nobody did anything (`without_an_act`, #273) | somebody may starve beside a full store |
  | one room kept open | one room, and one taking refused (`one_left`, `refused_once`); it gives a voice and not a living | a castaway has no place of its own |
  | claims that count while pressed (§3) | whoever is silent loses what it has | a thing is kept for one that may no longer want it |
  | a death is owed nothing but by agreement (ours until 28 December 2026) | to maim and then kill is owed the care, and to kill at once nothing (`finishing_pays`) | something is owed for care that nobody will need (#397, #399) |
  | nobody may be killed for saving itself from a blameless danger (#398) | a killing that is called a wrong has to be suffered, though it could be stopped; or somebody may be killed that did nothing | a guardian may kill somebody that only wanted to live (`one_goes`) |

  The model takes arguing, title, no room kept, claims that last, the care that a death is owed, and the guardian's leave. These are its author's choices.
- **What the many decisions serve.** Behind the results stand some two hundred and fifty decisions. All that are in use come under six headings ([register.md](register.md)): nobody's way to object is ended by another; what one rightly began is one's own till one lets it go; everybody answers for its own acts; only what others can tell counts; no more force than is needed; and what counts, counts the same. *They can't be ranked.* Where the first three pull apart it is asked whether both would lose as much, then whose act left it so, and then whose the thing is. That leaves open only a case that is its own mirror image, and there no rule that treats both alike can pick one (`mirror_is_silent`, #519). *The six were read off the decisions, so that those fit is no proof.* Tried on 48 cases drawn at random, and answered before the program was asked, they gave its answer in 46, but whoever answered knew the model (#518). The sentences behind them come to nine, as a draft ([six.md](six.md), #517).
- **Living with undecided rivals.** They may live apart: whoever asks to be let alone with its norm in a domain of its own grants the like to all that ask (`asks_grants`, #252), a commune as an owner. That doesn't say which domains (`any_division`), though one that others' coming or grabbing changes isn't one where one is let alone, which leaves title (`kept`, #255); and one robot may be such a domain by itself (`least_is_one`, #256). It doesn't reach whoever claims its norm over all. Nor does it follow from the norms' being undecided: a border held against one that grants none is a norm forced too (`borders_too`). Whoever denies the model is bound by it and isn't anybody's ward for being wrong: if objectors were, a wrong model would look like a right one (`none_counts`, #258).
- **Doubt about the norm.** The premises are chosen and not proved. Guerrero (2007) holds that whoever knows that it doesn't know whether a living thing counts is to blame for killing it, unless something of moral weight compels it. We have no answer that makes that idle: it is a reason for one's own conduct, over animals and over a full store alike. It isn't leave to force others. If doubt were enough to stop an act, each could stop the other (`each_may_stop`, #244).
- **Which contradiction.** "Performative contradiction" has five readings here (justification.md §9). The model's (a rule forbids some proposer's means) coincides with the logical one when a proposal uses exactly its proposer's means (`some_iff_logical`), and with advocacy, which is weaker, every result holds as well. If only the actual speaker's contradiction counts, a refutation holds when the one wronged is speaking, and the results against privilege are lost where only the privileged speak (`privileged_split`). If only rules forbidding all proposers' means count, slavery for all is refuted and little else (`forbid_all_refuted_every_way`). What lies between the speaker's reading and ours is impartiality and generality (`own_iff`, `two_steps`, #161): a privilege by name, or a verdict for the present only, escapes the speaker's contradiction (`named`, `stronger_now`) and is refuted by equal standing alone.
- **The argument from openness** (§1.1). Its premises are R5, R13, R17, R19, R21, R23 and R37, with the standard of proof (#156), or R35 in the place of R17 and R19, and none is proved. It can also be started from what it is to justify a rule *to somebody* (#191, #192). A rule that silences somebody can't be justified to its victim (`someone_left`), but may be to those it favours (`favoured`), unless an objection counts for what it says and not for who raises it (`justified_to_nobody`). Korsgaard's argument that reasons are public, as meanings are (1992: 94–99), suggests that premise and doesn't prove it (`only_told`), as Geuss and Nagel object (in Korsgaard 1996: 198, 208). For whoever claims a rule to be right it isn't needed.
- **The test, fresh start and openness.** Answerability and its persistence are derived, given the test as formalised (§3.6–3.7, ledger #32–33). What they rest on isn't. The test is one of a family, indexed by whose means a proposal must leave permitted; its refutations hold under every larger set and its uniqueness results belong to the largest (`refutation_monotone`, `smaller_passes_more`). A critic of persistence has to reject openness, which argumentation ethics shares with discourse ethics (Apel, Habermas).
- **Built-in notions.** Possession is a function of history with taking up and letting go built in, fixed by three principles of control, each needed (`title_unique`, `characteriseS_labelled`). A norm gives each resource one verdict per history, so a right split by kind of use can't be stated. The core assumes one holder at a time (F4); a good held by two at once is checked separately (#59, #60).
- **Bounds.** The core is proved at every length, and so are necessity, copies, resets, forced sale, who may stop an aggression, and grading by consequences. The other extensions (sections 4–6) are checked exhaustively at two to four rounds, two or three robots, one or two goods. The results that had been checked with two robots only were asked again with three or more (#380, #381, #386, #390). What they say stands, but some rules had passed only for want of a robot that they wrong. The engine's studies are bounded too (kernel.md §9.6).
- **The exemption's duration.** The test alone passes all four readings of §4. The results that turn on it are force and compensation after the act; self-ownership, possession, the characterisation and the refutation of excess force hold under every reading. premises.md lists each result's verdict under each reading, and a test keeps that list complete.
- **Positive duties.** A duty owed to somebody and not enforced is refuted only where to perform it crowds out its bearer's arguing (`crowding_out_refuted`), and is otherwise left open (`compatible_duty_passes`).
- **Metaethics.** The model makes no one argue, and derives no "ought" from facts. That something can't be avoided gives it no authority (Enoch 2006: 47–52); what is shown is which norms can't be proposed without contradicting what proposing them presupposes. The silent coercer isn't thereby outside the norms: its act is an aggression because of its victim's dialogue, which counts even where force prevented it (R1). Why anyone should argue at all is outside the model (Baginski, `papers/strategic-rational-agency.md`).
  *The bridge.* Avalos (2026) argues that no performative contradiction can refute a norm, because no norm is a precondition of an act. The model agrees: what a witness history refutes is a descriptive claim about a rule, that it guarantees its proposer what proposing it uses. Rejecting the rule takes the test as a premise (`AE.Form.refuted`, `bridge_needed`). That premise follows from publicity, itself normative, that a justified rule permits its own advocacy by everyone it applies to, given that proposing uses the proposer's means and that a rule permitting an act permits what the act needs (`bridge_of_publicity`); neither of these is idle (`use_needed`, `closure_needed`). Publicity in turn is two readings, each needed: some proposal of a justified rule is permitted, and if one is, every one is (`publicity_iff`). The refutations need less, only that a justified rule permits each proposer's means (`means_refutes`). As a constraint on which norms are admissible, the test plays the part that "ought implies can" plays for the unless clause of Russell's (2022) barrier to deriving normative conclusions from descriptive ones; Lean checks a two-field analogue of that barrier, not her theorem. Avalos's reductio, that a permission to stop arguing would make nonaggression temporary, is answered by a result: protection outlasts the dialogue (§3.6–3.7) (literature.md, AV1–AV13).

## 10. Conclusion

Argumentation ethics, made exact, is neither refuted nor proved wholesale. That a claim is open to criticism gives each its
body, for whoever claims a rule to be right, and with R37 puts the burden on whoever forbids; property follows if whoever may begin to argue from a
thing may finish, which needs to be a premise only for what somebody surely can spare, and has named rivals there (§1.1). By the second argument its core, self-ownership and
first possession of what arguing uses, follows from one standard of rational criticism, the only one of
the seven tried that survives its own test (and, for a good, the verdict of every standard that does and
starts afresh), and the facts of arguing, given that the test
leaves the proposer its means alone (R2, §3.6, which rests on security, R19). Its persistence
over time follows from openness. A justified rule may deprive nobody of the place it argues from, and title sees to that;
it provides no place to one that has none. Its extension to all goods rests on a premise
its critics were right to point at, which an economy of fiduciary robots supplies. A second route to title rests on publicity yielding only to
security (R27) and on any good's serving in arguing (F9), or on a rule's having no idle prohibition (R30). It gives title to the uses one makes, and to a whole thing only where they fill it. Defence in proportion, and only while the act lasts, follows where force can be
measured to the act (F10) and an act doesn't shield what must be taken to stop it (R29); elsewhere it rests on enforceability, on letting one finish and on being heard (#558), and on a decision on which losses count (#167). Where libertarian
theorists disagree among themselves, on force after the act, compensation, who may defend, title transfer, forced
sale, limited liability and arbitration, the model takes sides, with witnesses. Where the test can't take
sides (credit, fraud, acceptance of gifts, labour and abandonment, whether a lasting exemption is against
anyone, whether consequences grade an aggression, whether partners answer for each other), it says so, and as far as the test goes the choice is a convention. Later premises answer most of these (#384). Each
result is a fact about a rule, and the step to what is justified is one premise, stated as such. In the
engine the same order deters only through the certainty of detection, since severity beyond return is
not common ground. Every result is tied to its premises in a ledger, so a critic knows exactly where to aim.

## Appendix A. The first argument on goods and force, in full

*This was sections 4 and 5 of the short paper until it was shortened, and it is kept here as it stood. It takes the same steps as §1.1, with the details. P1 is R33, on the ground of R13; P2 is R37; P3 is R17 with R19; P4 is R23 and R21; P3′ is R35; P5 is R39. P1 says that a claim that a rule is right is open only if the rule itself keeps nobody who may have an objection from putting it, now, whatever others may lawfully do, unless every rule keeps somebody from it; and then nobody is made to go without for what only the other had a part in.*

### A.1 Goods: why may I not do this?

Being heard isn't enough here. A rule may let everyone speak and be moved by nothing: "you have been heard, and it stays forbidden" (`heard_unmoved`). Suppose therefore

> (P2) what a rule says of an act turns only on what tells against the act, and on whether one could object by it.

This is impartiality asked of acts: the same grounds, the same verdict. By itself it lets a rule forbid everything (`all_shut`). With P1 it doesn't. If something one could argue by were forbidden though nothing tells against it, then so would be all that is like it,
and with that every way to object that is left. So **every prohibition needs an answer** (`answers_follow`), and the burden is on whoever forbids, with no presumption of liberty supposed. A critic may let something tell *for* an act as well, that it is the only way left to object, and
permit just that (`only_that`). That is consistent, and gives everybody a place to speak from and nothing more.

Which answers count settles which rule it is (`answered_iff_tight`, `grounds_fix`). So the dispute over property is a dispute over answers.

One answer drops out. "Your use keeps me from it" is true of everybody's use of whatever one at a time can use, and tells against whoever gives it as much as against anyone. If it counts, the thing is shut to all
(`shut_out`). A mere wish is no answer. So a thing that nobody has touched, before anything has happened that might tell against using it, is open to whoever comes first.

What when something has been done with it, or has happened? Here a second thing does the work that everybody who argues asks for: to be let finish.

> (P3) whoever may begin to argue from a thing may finish, whatever happens and whatever others do meanwhile, and till then nobody else may use it so as to stop that.

Whoever leaves a claim open invites others to argue with it, and an argument that may be cut off can be begun and not made. P3 says nothing of property, of first users or of need. It takes one's place and tools as part of the argument one makes with them, since that argument is made from there.

**"Finish it elsewhere"** is the reply to expect. Nobody can say that of a body (`no_elsewhere`), so Hoppe's step from bodies to all scarce goods (1989: 160; we say *rivalrous*, since what counts is that one use stops another, and not that there is little) isn't immediate. Said of things every time, it lets nobody finish (`never_said`). So for whatever one may need to speak, P3 comes near to following from P1 and P2: somebody has to be left something to speak from, so some loss of a thing counts (`some_loss_counts`), and where others can't tell what is needed, that covers every use (`unsure_is_use`). "You have others" doesn't help, since those may be taken for the same reason (`alike_so_none`). A minimum marked beforehand *for each* doesn't stay safe as others come (`newcomer_unmarks`), so what lasts of it is title with a limit, and arguing gives no number for one. "Let me *begin* here" isn't the same claim: if beginning went before finishing, nobody would finish.

*What P3 is needed for.* Not for everything it says. For whatever one can't surely spare it follows from P1 and P2 (`finish_what_one_needs`), if want is told as it would be without the thing (below). *"But your use ended when you were put out."* Let it have ended. By P1 nobody may lawfully keep, from now on, what I can't be heard without (`no_lawful_keeper`). And for what I can spare, a passer-by that says no takes from me just what one that gives way does, so by P2 the one ends my use only if the other does (`a_refusal_ends_nothing`). *As a premise P3 is needed for what one surely can spare.* Even there a critic can be asked for less: that a rule doesn't let two put each other out in turn for ever. P3 has that already (`finishing_rests`). By P2, whatever lets one of two that are as well off take the thing lets the other take it back. So whoever has it keeps it (`alike_keeps`), and nobody has said that being first counts. Need is the only rival that comes to rest (`title_or_need`), and it does so only while nobody's want changes. You are hungry and take my spare loaf; later I am, and take it back. If like wants have like verdicts, a rule under which that can't happen, whatever else does, is one under which whoever began may finish (`rests_iff_finishes`). So P3 can be put without naming an owner, a beginning or a use. A critic can answer that a thing is to go wherever the want is, as often as it moves. That is consistent. *What is left to suppose is one verdict:* that what I can spare stays mine, though you want for it, where nobody's act put you in want (#520). Whatever ends a use for a want ends it only for a greater one (`only_to_greater_want`), so all else that P3 says against a taker is there without it. "It is anybody's" doesn't, and it contradicts nothing: whoever holds it has to accept that the two go on for ever.

*A ground for P3 against need* is that need doesn't ask. Take the principle that *whoever acts against another needs that one's consent, whatever either would lose.* It names no owner and no first user. If a lost chance had to be asked for, neither of two in like want might begin with what nobody has; so if somebody may, no chance counts (`no_chance_counts`). If the use of one that can spare the thing didn't count, two such could take it from each other for ever; so if they may not, every use counts (`title_by_consent`). Need passes both of these, and does it by weighing the taker's loss against the holder's (`need_asks_none`). Whoever weighs so says that a refusal is worth nothing where another wants the thing enough, and doesn't contradict itself. So this is a premise too, and no proof of P3.

*The robber refuses as well,* and as it stands the principle would forbid defence (`robber_too`). It has to speak of uses that aren't themselves against somebody. Since only what has begun can be ended, that is no circle: there is exactly one verdict on every act (`one_verdict`), and to stop an attack is no wrong while the attack is (`stopped`). Without before and after either of two that go against each other might be called the attacker (`either_way`). It has to be counted for each use of each thing. Whoever set out first may be the last to come to the place where you sit, and two neighbours may each be late, one with its chimney and one with its drain (`crossing`). Counted so, whoever was first at a thing is in the right there and nobody else is (`first_only`); two that came at once are both in the right, and neither may wrest it from the other (`tie`). The principle isn't enough by itself. That a guest isn't put out to die is had from P1, and that a wrongdoer's own goods answer for what it broke from what a wrong costs its doer (#495).

P3 speaks of arguing. That it reaches other uses takes one thing more:

> (P4) whose a thing is doesn't turn on who happens to be arguing; and by what one might not do one gains nothing, and takes nothing from anybody else.

*Who is arguing:* people argue to find out what a rule says, so the answer shouldn't change with the asking. Murphy and Callahan's "only while arguing" denies this for things, and consistently. The shortest reply is "then tell me before you take it": if a leave to take survives being told, and whoever is told may answer, there is no leave against the silent (`no_secret_leave`). *What was forbidden:* if whoever takes a thing had it by that, force would settle what words are for. What a wrong may cost its *doer* is another matter: title asks only that it gains nothing and that nobody else is touched (`no_gain_is_enough`, #403).

*And what merely happens?* A drought comes, or an illness, or want. Once somebody has begun, P3 lets it finish all the same. Suppose the want comes first. What the one in want loses is the same whether the other begins or goes on. So by P2, unless something tells against beginning that doesn't tell against going on, the beginning is open too (`from_going_on`), and whoever thinks otherwise has to name it (`names_the_moment`).

Say last what letting go is: whoever began when a thing was open leaves it as if it hadn't used it. Then **first possession is the only rule** (`only_title`, `title_from_grounds`), and it does meet all of this (`title_can_be_met`). That nobody gains by a wrong isn't needed for it (`title_from_less`). Nor is it a premise of its own that arguing makes no difference, if who is arguing isn't among what tells against an act (`title_from_two`). On any record of acts and of whatever else happens, what nobody has is open to all, and what somebody rightly began to use is its alone until it lets go. The rules it is chosen from may look at anything, want included, and none of the conditions names an answer, a first user or need. Whoever refuses the conclusion has to refuse one of them.

**The start.** Why should what nobody has be open to whoever comes? Somebody may hold a word against it, a journey, or want. One question goes to all three: what does my using the thing bring you (P2)?
- *A word:* "I told first that it is there" (after Kirzner 1978: 201). That the thing is gone my using it brings to all alike, and you have every use you had before (`word_loses_no_use`). So **a thing is shut to one by what others do with it, and not by what they say about it.** The rival contradicts nothing, but by it one look at the sky closes every rock in it, and nobody uses any (`one_look`).
- *A journey:* "I set out first." To have flown for nothing is to lose a chance, and whichever of us lands, the other loses it. What counts is a use, and a use of a place begins when one can no longer turn away from it and others can tell. Begun on setting out, a slow ship could hold a place at will (`slow_holds`).
- *Want:* what nobody has goes to those in want first, and is title once it is taken up (`need_first_meets`). Provisos since Locke are about this (Nozick 1974: 178; Otsuka 2003: 24). Let one unit be left, and two in want. Whoever takes it, one of them is left without; so what tells against a stranger's taking tells against theirs, and by P2 it is shut to all three (`chance_shuts_all`). If going by the count is to avoid this, it has to refuse going on along with beginning (`refused_before_and_after`), and gives up P3. What is left is that the same loss bars a beginning and doesn't end a use (`only_the_moment`).

**One measure.** Need may be pressed at the start, against whoever has begun, or both. All of it can be put as one question: which losses count? A loss can be told by its kind, a use that ends or a chance that is gone, or by the need of whoever has it. Suppose

> (P5) between two that have done nothing to each other, one measure of which losses count holds throughout, at the start and after it.

The result above doesn't need this. It shows where need has to part from it. Ask two things that don't mention title: whoever uses the last thing it has keeps it, or else it isn't heard; and of two that want a thing nobody uses, one may have it. *Need alone won't do.* If the last use is kept even from one that needs it as much, then by the same measure neither of two in the same want may begin (`need_alone_shuts`). *The kind alone is title:* if the last use counts, every use does, and if one lost chance doesn't, none does (`kind_alone_is_title`). Every other rule that goes by these two mixes them (`other_rules_mix`). It tells the starving newcomer that need is no reason, and the owner that it has enough; or it lets another's need bar the first to come, and not one that began a moment before. That contradicts nothing. It has to say why.

One rival keeps to a single question and isn't title: *only a loss that ends a hearing counts* (`heard_is_one_question`). Beyond what one needs so as to live and be heard, nothing is then safe for anybody, the poor one it was given to no more than the rich one it was taken from (`safe_for_nobody`), and nobody can sell or lend it (`swap_secures_nothing`). Where no longest life is known, whatever is worth any bread may be needed some day, and the rival comes to title (`some_time_it_breaks`). For mortals it opens great fortunes, as far as they are surely more than their holder could ever need.

**Want without the thing.** The one that has the last loaf isn't hungry, and only because of the loaf. If want is told with the thing in hand, two hungry ones hand one loaf to and fro (`with_it_never_rests`). Told without it, need leaves a last loaf where it is, and by its own measure reaches only what can be spared (`only_what_is_spare`).

**Need at its best** has the same border: *who lacks may take what is surely more than its holder could need.* Without that border everybody may take from everybody (`always_yields`), or whoever saves is drained (`drained`). Where a bad harvest may come and nobody knows how many, no set store is surely enough (`no_set_exemption`), and nothing may be taken. *Who can tell that there is something to spare?* One has to know how long the holder may live, how much it may need in a day at worst, and how many may come to be in its care. If one of the three isn't known, nothing surely is, and a store that enough owners share isn't either, however great it is (`enough_owners`, `others_in_its_care`). Where all are known and one holder keeps grain for a thousand lives, need stands (`it_stands`), and title has only P3 to say against it. This form is steady, and nothing here refutes it. It is against P5, and against saying that nobody owes anything for what it had no part in. An equal start, and title after it, is steady too, and leaves whoever comes a day later with nothing (`by_arrival`).

**The price** is plain, and we have looked for it. Three robots were followed through every permitted course, first with fields that last, then with seed to be kept and harvests that may fail. In the first search one that begins with a field, and keeps it, never dies, whatever the others do, and that holds as well where it is walled in or in debt. *One that comes with nothing may die though a field for it stands idle, and nobody has done anything that may be stopped* (`idle_is_lawful`). It may die beside land that is still open, if what lies between is another's, so "there is open land" is no answer to it. One gift is enough to prevent it (`one_gives`), and nobody owes it. In the second, need at its best kept every saver alive that title does, and at times one that came with nothing. How many survive isn't a measure that arguing supplies, since one has to say whose survival, and a number doesn't see who was lost (`replaced_counts_alike`). So this tells what the rule may cost, and not that it is wrong. A reader may still refuse P3, P4 or P5 on account of it.

What can be said to whoever feels the pull of the last water hole (Waldron 1992: 24) is that thirst may be nobody's act, but moving its loss is somebody's, who then has to make it good (`must_repay`). And if want alone gives a claim on strangers, whoever can bring another to want can end a third one's claim (`want_alone`).

**Two more rivals** contradict nothing.
- *All in common:* "not everyone has agreed" shuts what nobody has used to everybody. Without exception it shuts the places people would agree from, and P1 excludes it (`unagreed_silences`). With those left free, ask who has to agree. If those there on the first day, coming first counts after all. If whoever has come, each newcomer ends what others rightly began (`coming_ends`), against P3.
- *Tenure by the act:* one has let go as soon as the act is over. Read letting go so, and the same conditions give a title that lasts as long as the act.

**When has somebody let go?** The second is the serious one, and it can be narrowed. Whoever ends another's claim has to be sure that the use is over (`one_standard`), and short of its user's word whatever is seen might be a
pause. So a sign that never calls a use over too soon shows only with that word (`only_word`), and that is title; any other sign would, in some case, cut off somebody who wasn't finished (`some_cut`). Nor need a thing lie idle: its owner may let another use it meanwhile, which gives way on its return (`meanwhile_open`), and then the rival permits more only when both
want the thing at once (`only_on_return`). If whoever comes back begins a new use, the other's first reply ends the use an argument is made from (`reply_ends`).

**The same rule from the answer that counts.** Suppose that the one answer to "why may I not use this?" is

> (P3′) you would stop a use that was begun when nothing told against it, and wasn't let go.

Then first possession is the only rule (`title_only`), and P3 isn't needed, so whoever holds that an argument can be finished anywhere may still meet it here. But P3′ is close to its conclusion, and openness doesn't choose it (`floor`). It can be traded for four conditions that name no answer (`four_conditions`), and follows for whoever asks to be let alone with what it has (`let_alone_title`).

**Pay or be seized.** One gap is left by section 3 of the short paper. If it is enough to have some conduct that ends the force, a tribute is in order: whoever is seized unless it pays can end it by paying (`tribute_open`). P3 and P4 close it. Each began to use its body before anybody else could. That it didn't pay, or didn't serve, is one more thing that happened, and nobody else may use its body for that (`idle_or_not`).
Does that shield an attacker too, whose attack is also something that happened? No: section 3 of the short paper lets force fall on an act that uses another's means, for as long as it goes on. Whoever sits idle uses nobody's means but its own, so there is no such act to stop. By P3′ the same comes out in one step (`stopped_iff`, `no_tribute`). Nor has such a one agreed by living here (`no_way_out`). So there is no forced labour, no tax on what is one's own, and no enforceable duty to rescue. A surgeon that stops half way isn't made to serve either. It gives back what it was paid for finishing, and does harm by neglect if it leaves the patient asleep, so that this one can't call another.

*Can one be made to serve as long as one may object?* Friedman (1988) puts it that we owe others all our time but for defending that rule. If whoever objects may be stopped, that is against P1. If objecting is free as well, others can't tell when it is over, and only one that says so can be made to serve (`only_the_willing`).

Let need go before P3, and tribute to need is back, in goods and in labour alike (`need_returns`).

**How much one use takes.** Many things hold several users. If a rule refuses what would stop a standing use, and nothing else, title is to uses: a robot owns the whole of a thing exactly when any use by another would stop one of its
own (`whole_iff`). Whoever has worked all of it meets that (`work_fills`); whoever uses a corner owns the corner (`corner`). This is less than ownership of land is often taken to mean. Whoever walked a way before the land was taken may go on walking it until it gives that up (`never_closed`; so Hoppe 2011 of a village's path), and by the way one came one gets out again (`way_back`). Newcomers have nothing by this.

**A place to stand.** Lasting title in every place might leave a newcomer none. But whoever is made has a place from its maker (`maker_supplies`). Nobody may be deprived of a place to argue that it has and doesn't part with (R18), which title already gives (`place_kept`). *The price:*
one whose place is destroyed by nobody has no claim to another (`ruined`), since nobody owes anything over what it had no part in (`disaster`). A community has good reason to agree on keeping one room open (`one_left`). Without that it may use a room that stands empty only by its owner's leave (`may_not_enter`, #469, #563). In any other it is without leave and owes; but by P1 it isn't put out to die, unless somebody else couldn't be heard if it stayed (`put_out_heard`). Nor does the owner have to supply it: one may stop giving, and may not take away what is there (`stop_giving`). Whoever is there by the owner's own act isn't put out even then (`put_out_only`), unless it knew that it had to go, could have gone in time and didn't (`guest_out_iff`). To say that it is left no worse than if it had never come won't do, since by that measure the rescued might be enslaved (`as_good_as_dead`). An owner may keep out whoever has no leave to be there, and needs no reason (#563). One at the door, or at another's bread, is told only to leave off, which leaves it what doing nothing would (`leave_off`). So an owner may be shut out for a time by somebody it never wronged. That the castaway may be the ship's owner, or its captain's creditor, gives it a hearing and not a berth, since anybody might own anything.

**Land that was stolen once.** Most land was seized at some time, and a title that never lapses may seem to condemn whoever holds it now. But whoever takes a thing back must be sure that it takes it from nobody whose it is, so as evidence fades fewer may (`who_may_reclaim`, `time_narrows`), and a holder that had no part in the wrong goes on until a claim is shown. Even then it isn't put out where it would die of that, unless the owner couldn't live or be heard otherwise (`back_iff`). *The price:* a people that surely was robbed gets nothing if it can't show who its heirs are.

### A.2 When force may be used

**How much.** Nobody may be deprived of what it argues from (R18), unless every choice would deprive somebody (R20). So killing answers only a wrong that would itself deprive someone of arguing, and never one against goods (`lethal_ceiling`). Force may
take no kind of loss that counts and that the wrong, or the danger, wouldn't cause (`proportion`); we count what no goods can make up for, so a thief may be held and not maimed. What force takes is told without the forbidden act: somebody that starves may be kept from another's bread, since that puts it back where it would have been (`put_back`), and may not be shot for it (`shot`). That is so of whoever is told to leave off. Whoever is told to go, and would die of going, isn't put back into the sea (`put_out_heard`). The price is that somebody may starve beside a full store, and its owner has wronged nobody. Within that, something milder rules out what is stronger if it does as well in every way things may be, for the defender too (`sure_rules_out`).

**An argument carried on during an attack** isn't protected as a use of its own: a forbidden act changes no permitted use (R21), and the attacker can keep its arguing by stopping, as its victim can't (`attack_unshielded`).

**Doubt.** Whoever acts against another has to be sure, unless the other made the doubt by its own wrong (`one_standard`) or is only pausing at what isn't its own, and no degree short of sure will do (`degree_fails`). It goes by what it can tell itself, and others by what is shown to them. So one that was sure and wrong owes what it took, and isn't held if it shows that it couldn't tell. The price: whoever defends itself where nobody sees it, and can show nothing, answers as if it had attacked. So whoever attacked a life may be held while it is open whether the attack is over or only paused, and no longer (`hold_only`, `shown_ends`).
Where nothing would show that it has stopped, P1 yields, and the doubt is its own making (`somebody_left`). One may strike first only at one that is armed, was asked, didn't stand down and can't be stopped by less (`stand_down_only`), except where waiting for the answer would clearly cost a life (`hurry_only`). Whoever comes upon a fight sees who strikes and not who began, so it may kill neither (`late_may_kill_none`), unless one strikes somebody that has stopped (`stopped_is_stopped`). And before what can't be undone one asks, if there is time: whoever doesn't answers as if it had been told (`not_asking_saves_nothing`).

**The rules together.** Put on one situation, some of these clashed. Repaired, they come to six questions. Is there something to stop, or to save? Is that sure, or, for a hold, is the doubt of the other's own making? Does the act take no more than it saves? Does nothing milder do as well? Is nobody uninvolved left worse off? And where it takes most, is that for a wrong of the other's own, or for a last step that it chose and that left room for only one? Six yeses permit it, and none of the six is idle (`bounds`, `none_idle`, `needed`). `docs/rules.md` has them in full, as the checker asks them. A hard consequence: an attacker in a crowd may often not be shot at.

All of them stand in one table (`docs/rules.md`), asked of 14,336 cases, and the six questions come to the table wherever they are asked (#396). As first worded they didn't: they would have let a guest be struck where a life was at stake. As stated here nothing clashes, which doesn't show that they are right. One measure runs through it: *however things may be, an act takes no more than it saves* (`may_bars`).

**Where nobody did wrong.** To wait until a danger is sure is to wait for the harm (`sure_waits`), and to act on any doubt stops everything (`any_doubt_stops_all`). So a *thing* that may cost what can't be made good may be stopped in a way that can be undone, at the cost of whoever stops it (`stop_only`), unless those at risk agreed to it or do the like. No person is touched for being the danger (`doubt_only_undoes`).

**Where many do a little.** A thousand small fires make somebody ill, and none of them does. What counts against each is what its act brought, with what was there before (`parts_make_the_whole`). So whoever lights one while there is room may go on, whoever comes when the air is full has to stop, and the harm never comes (`never_reached`). The price: the late may not burn, and the early may.

**What is owed.** A loss that is over stops no use any more, so compensation doesn't follow from section 4 of the short paper. It needs liability (R7″). Its ground is that a loss falls on somebody, and on any other rule it falls on someone who did no wrong (`else_innocent`), if what is one's own includes what one is
entitled to and not only the thing. Owed is what the victim lost however things would have gone (`certain`), and, of what the loss grew into afterwards by itself, no more than stopping that would have cost it (`cap_least`). Nobody has to guard against another's wrong beforehand: whoever left its door open is owed all that was taken, and not only what a lock would have cost (`price_of_a_lock`). A life has no price others can be sure of (`no_price`), a hard consequence. But what a deadly blow took is owed for as if its victim had lived, so that whoever takes more never owes less (`more_never_less`): the care that would have stood in for it, until the victim would surely be gone (`never_short`). The use of a stolen tool is owed for in the same way until it comes back, though it might have broken the next day (`tool_and_care`). If something happens later that may have ended it anyway, and nobody can tell, the wrong made that doubt and its doer bears it. A debtor is left what it needs so as to live and be heard, and the rest stays owed. One exception stands: where its victim is in want by that very wrong, and one of the two has to go without, it is the debtor: its last loaf goes, and the last place it has, but no part of its body (#339, #456). What it gives away takes the claim along as far as a creditor could have reached it before (`as_far_as_before`).

## Reproducibility

`./reproduce.sh` (at the top of the repository) runs every step below and regenerates every reported
table into `out/`, comparing each with the golden file that pins it; `--all` includes the slow ones.
`cargo test --release` (in `rust/`) checks every report against golden files; `AE_GOLDEN_ALL=1` adds the
slow ones. `lean Justify.lean` (in `lean/`) checks every theorem, and `lean/axioms.sh` lists the axioms
each depends on. `ae justify premises` lists the model's switches. Toolchains: Lean is pinned by
`lean/lean-toolchain` (v4.36.0); the Rust dependencies by `rust/Cargo.lock` (edition 2021, checked with
rustc 1.93.1). The numbers in this draft are those of the commit it is read at; the counts in the README
(theorems, results, claims) are checked against their files by `cargo test --test ledger`. Sampled
estimates are printed with standard errors and effective sample sizes, and differ by seed; exhaustive
counts don't.

## References

Each entry's details, how it was read and whether they were checked against a primary source are in
[references.md](references.md); the entries it marks not checked are to be checked before submission.

- Gewirth, A. (1978). *Reason and Morality.* Chicago: University of Chicago Press. (read in part)
- Gewirth, A. (1979). "The Basis and Content of Human Rights." *Georgia Law Review* 13: 1143–70. (read)
- Kirzner, I. (1978). "Entrepreneurship, Entitlement, and Economic Justice." In P. Vallentyne and H. Steiner (eds.), *Left-Libertarianism and Its Critics.* Basingstoke: Palgrave, 2000, 191–213.
- Nozick, R. (1974). *Anarchy, State, and Utopia.* New York: Basic Books. (read in part)
- Enoch, D. (2006). "Agency, Shmagency: Why Normativity Won't Come from What Is Constitutive of Action."
  *Philosophical Review* 115(2). (read; the pages cited are those of a copy that runs from p. 31)
- Otsuka, M. (2003). *Libertarianism without Inequality.* Oxford: Oxford University Press.
- Regis, E., Jr. (ed.) (1984). *Gewirth's Ethical Rationalism: Critical Essays with a Reply by Alan Gewirth.*
  University of Chicago Press. (read)
- Guerrero, A. A. (2007). "Don't Know, Don't Kill: Moral Ignorance, Culpability, and Caution." *Philosophical Studies*
  136: 59–97. (read in part)
- Dominiak, Ł. (2023). "Argumentation Ethics, Self-Ownership, and Hohfeldian Analysis of Rights." *Journal
  of Libertarian Studies* 27(1): 19–37. (read)
- Dominiak, Ł., Wysocki, I., and Wójtowicz, S. (2023). "Dialogical Estoppel, Erga Omnes Rights, and the
  Libertarian Theory of Punishment and Self-Defense." *Journal of Libertarian Studies* 27(1): 38–61. (read)
- Friedman, D. (1988). "The Trouble with Hoppe." *Liberty* 2(2): 44.
- Frederick, D. (2013). "Hoppe's Derivation of Self-Ownership from Argumentation: Analysis and Critique."
  *Reason Papers* 35(1): 92–106.
- Brennan, J. (2013). "Hoppe's Argumentation Ethics Argument Refuted in Under 60 Seconds." *Bleeding Heart
  Libertarians*, 12 December.
- Young, A. T. (2015). "Argumentation Ethics and the Question of Self-Ownership." *Journal of Private
  Enterprise* 30(3): 79–88; van Dun, F. (2015). "Reply to Andrew Young." Ibid., 89–102.
- Waldron, J. (1992). "Superseding Historic Injustice." *Ethics* 103(1): 4–28. (read)
- Wollen, A. (2022). "Libertarianism and Conjoined Twins." *Philosophia* 50(4): 2183–92.
- Stayton, L. (2025). "Universalizability and Inescapability: Argumentation Ethic's Fatal Double Bind."
  PhilArchive, STAUAI-2. (read)
- Ashbach, J. (2021). "Limited Self-Ownership: The Failure of Argumentation Ethics." *Journal of
  Libertarian Studies* 25(1): 272–98. (read)
- Theodoro, J. M. (2026). "Metaethics: Reconstructing Hoppean Argumentation Ethics." *Journal of
  Libertarian Studies* 30(1): 16–23. (read)
- Hoppe, H.-H. (2016). "On the Ethics of Argumentation." Lecture, Property and Freedom Society, Bodrum. (read)
- Kant, I. (1797). *The Philosophy of Law.* Trans. W. Hastie. Edinburgh: T. & T. Clark, 1887. (read in part)
- Kheir, H. (2023). "Bridging the Use-Ownership Gap: A Reformulation of Hoppe's Argumentation Ethics on
  Praxeological Grounds." *Journal of Libertarian Studies* 27(1): 115–34. (read)
- Russell, G. (2022). "How to Prove Hume's Law." *Journal of Philosophical Logic* 51: 603–32. (read)
- Avalos, T. (2026). "Dissecting Hoppe's Argumentation Ethics." *Journal of Libertarian Studies* 30(1):
  152–72. doi:10.35297/001c.164811. (read)
- Baginski, C. (2026). "Strategic Reciprocity and the Transcendental Preservation of Rational Agency:
  Reconstructing Argumentation Ethics Beyond the Is–Ought Divide." Draft, `papers/strategic-rational-agency.md`.
  (read)
- Eabrasu, M. (2009). "A Reply to the Current Critiques Formulated Against Hoppe's Argumentation Ethics."
  *Libertarian Papers* 1, art. 20. (read)
- Godefridi, D. (2004). "Faut-il supprimer l'Etat? Vertiges anarchistes d'une certaine pensée libérale."
  *Le Banquet* 21 (October). (via Eabrasu)
- Korsgaard, C. M. (1992). "The Sources of Normativity." *The Tanner Lectures on Human Values* 12: 19–112. (lecture IV read)
- Korsgaard, C. M. (1996). *The Sources of Normativity.* With G. A. Cohen, R. Geuss, T. Nagel and B. Williams, ed. O. O'Neill. Cambridge: Cambridge University Press. (read in part)
- Kinsella, N. S. (1997). "A Libertarian Theory of Punishment and Rights." *Loyola of Los Angeles Law Review*
  30: 607–45; rev. as ch. 5 of *Legal Foundations of a Free Society* (2023). (read)
- Kinsella, N. S. (1992). "Estoppel: A New Justification for Individual Rights." *Reason Papers* 17: 61–74.
  (read)
- Kinsella, N. S. (1996b). "Punishment and Proportionality: The Estoppel Approach." *Journal of Libertarian
  Studies* 12(1): 51–73. (read)
- Slenzok, N. (2022). "The Libertarian Argumentation Ethics, the Transcendental Pragmatics of Language,
  and the Conflict-Freedom Principle." *Analiza i Egzystencja* 58: 35–64. doi:10.18276/aie.2022.58-03. (read)
- Slenzok, N. (2026). "Non-Aggression, Freedom, and Argumentation Ethics: Avoiding Circularity." In Ł. Dominiak, I. Wysocki,
  S. Wójtowicz and D. Megger (eds.), *Reinterpreting Libertarianism*, 134–56. Routledge. doi:10.4324/9781003585428-9. (read)
- Terrell, T. D. (2000). "The Origin of Property Rights: A Critique of Rothbard and Hoppe on Natural
  Rights." *Faith & Economics* 36 (Fall). (via Eabrasu)
- van Dun, F. (2009). "Argumentation Ethics and the Philosophy of Freedom." *Libertarian Papers* 1, art.
  19. (read in part)
- Apel, K.-O. (1980). *Towards a Transformation of Philosophy.* Trans. G. Adey and D. Frisby. London:
  Routledge & Kegan Paul.
- Habermas, J. (1990). *Moral Consciousness and Communicative Action.* Trans. C. Lenhardt and
  S. W. Nicholsen. Cambridge, MA: MIT Press.
- Hoppe, H.-H. (1988). "The Ultimate Justification of the Private Property Ethic." *Liberty* 2(1): 20–22.
- Hoppe, H.-H. (1989). *A Theory of Socialism and Capitalism.* Boston: Kluwer.
- Hoppe, H.-H. (2011). "Of Private, Common, and Public Property and the Rationale for Total Privatization." *Libertarian Papers* 3(1): 1–13.
- Kinsella, N. S. (1996a). "New Rationalist Directions in Libertarian Rights Theory." *Journal of
  Libertarian Studies* 12(2): 313–26.
- Kinsella, N. S. (2003). "A Libertarian Theory of Contract: Title Transfer, Binding Promises, and
  Inalienability." *Journal of Libertarian Studies* 17(2): 11–37.
- Murphy, R. P., and Callahan, G. (2006). "Hans-Hermann Hoppe's Argumentation Ethic: A Critique." *Journal
  of Libertarian Studies* 20(2): 53–64. (read)
- Rothbard, M. N. (1982). *The Ethics of Liberty.* Humanities Press.
