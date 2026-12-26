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
forbidden only for an answer. Openness doesn't choose the answer. If the one that counts is that a use rightly begun would
be stopped, first possession is the only rule for goods; need, surplus and tenure by the act remain as named
rivals. The second argument asks which standards for argument survive being proposed. Among all functions from a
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
every model of the premises, which include empirical facts about bodies and scarcity): arguing over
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

This is the first of two arguments, and the one that asks least. paper-short.md gives it at more length. The second, the self-application test, is the subject of sections 2 and 3, and what the two share is said at the end.

1. **A claim is open to criticism.** Whoever says that a rule is *right*, and not only that it suits it, makes a claim, and relies on its errors coming to light. We take that to mean that the rule claimed keeps nobody who may have an objection from putting it, whenever it is claimed (R13(a), #202). Somebody may have
   an objection that nobody else has: what was done to it, what it saw, whether it agrees. All of them come out, whatever they are, exactly if everyone is heard (`everyone_needed`). So the master, who may speak, still can't claim that slavery is right. *Who may refuse:* whoever holds that it is enough to answer what
   reaches it, though by that measure to silence everybody makes any claim open, and it can't say that nothing stands against its rule (`anything_ready`, `sure_iff_heard`, #209); and whoever claims only that the rule suits it (`suits_me`). Neither contradicts itself.
2. **Each has its body.** To be heard is to have some way to object left, whatever others may lawfully do, and the body is in every way (`body_from_openness`, #193). One asleep has no way now, and takes R23 besides. *All of it:* one could object without a second kidney, but nobody can take it without using the body it is in
   (`no_part_alone`, #206). *Now, and not some day:* until an objection is heard, the act goes on whether it is good or not (`same_either_way`), and to be used against one's will is a loss nothing undoes, so the hearing has to come first (`before_use`, #210). *Who may refuse:* whoever holds that a time of service can be paid for. Losing one's voice changes nothing in what one is (`faculty_only`, #208).
3. **An attack may be resisted, until it stops.** Taken without exception, step 2 would shield an attacker too (`defence_clash`, #196). But an attacker can be heard by stopping. What must be left to somebody is some lawful conduct of its own, from now on, under which it is heard: force that ends when the attack does leaves that (`defence_open`), and force that
   goes on whatever its target does doesn't (`late_unheard`). Where every rule leaves somebody without, it yields (`somebody_left`, #198). How much force is a question apart (section 4).
4. **A prohibition needs an answer.** One may be heard and nothing come of it (`heard_unmoved`). But let what a rule says of an act turn only on what tells against the act, and on whether one could object by it (R37). Then a rule that forbade one thing for nothing would forbid every way of objecting (`answers_follow`, #204). So the burden is on whoever forbids. The same is asked of what is done
   to a body (`stopped_iff`, #197). *Who may refuse:* whoever lets something tell for an act as well, and permits just what is needed to object (`only_that`).
5. **The answer that counts** is that one would stop a use begun when nothing told against it, and not let go (R35). Then first possession is the only rule (`title_only`, #194), and nobody may be seized for keeping its own or not serving (`no_tribute`). *This is where the argument for goods is exposed.* Openness doesn't choose the answer (#205). It shuts out a mere wish and "not everyone has agreed", which leave nobody
   a way to object; it stops need at the body, and title at the castaway, who may not be put out where it can't live; and above that floor any answer passes (`floor`). The answer is close to its conclusion, and can be traded for four conditions that name neither an answer nor a first user (`four_conditions`, #199). *The rivals:* need that overrides it, which R31 leaves out, and which can't end a use that was rightly begun even without R31 (`lasts`, #273); ownership in common with places left
   free, left out by R27; and a claim on what others have to spare, which is a cap on what anyone may use, or falls on whoever saved (`bound_iff`, `saver_pays`, #207). A cap can be kept without using anybody (`unprotected`), but one that serves everybody falls as others come, and rewards whoever makes more of them (`arrival_lowers`, `heads_pay`, #211); mended, it is title from an equal start. That rival stands: it serves whoever is there and slow, and leaves whoever comes a day after the count with nothing (`by_arrival`, #212).
   *What the answer rests on.* Not on what every claimant has granted, which speaks of bodies and can't tell two rules on goods apart (`silent_on_goods`, #262). It does follow for whoever asks to be let alone with what it has: if no act of another's changes whose a thing is, and what nobody has is its next user's, first possession is the only rule (`let_alone_title`). What stays open even then is need at the first taking, the proviso. At its nearest to acts it says "you leave me worse off than if you had never come" (Nozick 1974: 178–182), which R31 as worded doesn't exclude. But that settles nothing (#268). Where there isn't enough for the uses of both, the owner can say the same of the stranger (`each_other`); where there is enough, the thing is open to the stranger anyway (`open_anyway`). What is left is to weigh the two losses, which is title that yields in want (§9). And a rule that treats both alike and settles every case has to come back to who had the thing before, at the latest where both stand to lose alike (`says_nothing`, `never_alike`). So need can be put before first use, and not in its place. Put there, it is a line between losses, and whoever wants it has to say why the line lies where it does (#269). Title draws none. Apart from its opposite it is the only rule by which nobody's leave ends without an act (`first_or_newcomer`, `ends_by_nobody`): so R31 stands between the two. It doesn't stand there alone once the first has rightly begun: if whoever may begin to argue from a thing may finish whatever happens (R17, R19), and the verdict doesn't turn on who argues (R23), nothing that merely happens ends a use (`no_matter_what`, #273). What is left to R31 is want that is there before anybody has begun (`need_first_meets`). Five forms of need stand; criticisms.md §7 lists them all.
6. **Title lasts,** if a pause doesn't end a use (R36). Whoever ends another's claim has to be sure that the use is over (#156), and short of its user's word whatever is seen might be a pause (`only_word`, #195). If any pause ended a use, the other's first reply would end the one an argument is made from (`reply_ends`), and if replies are let pass, and other uses are treated as arguing is (R23), none does (`from_replies`, #201). *Who may refuse:*
   whoever holds that an argument can be finished elsewhere, which denies R13(b). *That answer has a price (#263).* Given every time, it lets nobody finish (`never_said`), so it must stop after some number of moves (`must_stop`). And others can't tell whether elsewhere will do: if whoever moves a speaker has to be sure of it, it may do so only by the speaker's word (`by_its_word`), and what one has in its own right and has once said is its own stays so until it lets go (`let_me_have`). That needs neither R13(b) nor R17, R23 or R36. It is said of what one has rightly: a borrower or a thief can't keep a thing by talking on (`one_rule`, #267). Others may use a thing meanwhile, if they spoil nothing and give way (#113).

What nobody claims to be right isn't reached by this: whoever uses a rule and claims nothing for it contradicts nothing (`still_used`), and may be judged by the rules that others can claim. For the body there is a second route, which does reach it. That one didn't know the law is no excuse, but only where one could have known. So let a norm bind only whom it leaves able to find it out and to check it, whatever others may lawfully do (R38, #213). Then any norm that binds everybody leaves each its body, whichever norm is right (`binds_all`): to leave another's body alone is wrong by none of them, and to take it is wrong by each (`safe_either_way`). *Who may refuse:* whoever holds that a norm binds some and leaves the others outside it (`outlaw`), who then do no wrong by resisting; whoever holds that it is enough to be told; whoever holds that one is left less able by being kept from what one *needs*, and not only by losing what one is using, as we read it (`kept_out`, #243), though then no norm binds two where there is one seat (`one_seat`); and whoever holds that no norm binds anybody, and then has no complaint against being stopped. That last view is outside this paper, which asks what a norm for everybody must be like if there is one: that it would excuse any atrocity is its price and no refutation, and that no norm has been proved is no proof that there is none. Nor does the paper prove that there is such a norm, and it gives nobody a duty to look for it (`search_unasked`). *Is the silent one a gap in the argument?* Not for the question whether the model can be denied: to object is to claim, so whoever puts a rival rule for all has granted bodies in putting it (`every_critic`), and whoever claims nothing has put none (`not_a_critic`, #265). Habermas (1990: 99–102) sees the same way out and closes it by the fact that people can't leave the practice of giving reasons for long. A robot might, and we leave it open. That arguing can't be argued away (`no_standing_reason`) gives nobody a duty to argue. Put on 1260 situations with the rules of force, steps 3 to 6 as first written clashed in 58, and with four repairs in none (#196); the repairs were chosen so that the rules fit.

**The two arguments** agree on the body and on first possession. They aren't independent, since both start from what arguing needs and both use openness. But they are exposed in different places: the first, for goods, in which answer counts, and the second in what a proposal is said to presuppose (R2, R17) and in the bridge from failing the test to being unjustified (section 9).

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
§2.1 maps one onto the other.

1. **Self-ownership.** Under answerability, each body is its robot's, and no other verdict survives, for
   every horizon and any number of robots (`self_ownership`, `passes`).
2. **The rivals fail.** Every rival standard fails the self-application test on a concrete history, and on
   an extension of it of every length (`rivals_every_length`). In particular the standard under which only
   dialogues actually in progress count, the formal content of Murphy and Callahan's objection, fails: a
   proposer is not guaranteed its own body (`actual_fails_every`).
3. **Possession.** Given `reliance`, the good is its first peaceful holder's until it lets it go, and only
   that verdict survives (`counts_iff`, `verdict`). `reliance` is forced for the goods arguing needs: a
   critic who rejects it for room or sustenance can be deprived of them mid-argument, and its standard
   fails the test (`no_reliance_fails`). If title lasts in every room, a robot that has no place when all are
   taken may argue in none (`tenure_bars`). But whoever comes was somewhere, and whoever is made has a place from its maker. So we read universality as asking that nobody be
   *deprived* of a place to argue (R18), which the other conditions already give: a place stays its owner's alone until it parts with it (`place_kept`, `all_owned`, #154). The price is that
   one whose place is destroyed by nobody has no claim to another (`ruined`). It may use a room that stands empty until the owner needs it, but no room is its own (`mended`, #246). A community that won't pay it can keep a room open to all, by turns or shared (R18′). One is enough, and first possession holds in
   the others (`forum_secure`, `forum_elsewhere`; ledger #62). Who goes first there must come from outside, by lottery or arrival: a rule that treats robots alike can't choose (`impartial_bars`). For what arguing
   uses up, a reserve serves everyone, if it is at most one unit short of the number of robots (`reserve_iff`, #65), and with too little for all no rule can be faulted for leaving someone out (R20, #64).
   There is also a route to title that doesn't start from the test, whose wording already gives the first holder tenure. If what nobody
   has used is open, a permitted use is its user's alone (R19) and may go on (R24), a forbidden act changes nothing (R21), and letting go frees the good (R5), then
   first possession is the only rule (`settled_unique`, #66). Without R24 a rule that gives a thing to its finder for a set time passes as well (`term_ends`, #78).
   R24 follows if proposals count as acts (R17): an act takes as long as it takes, and a set time cuts off the longer ones (`acts_iff`, `term_cuts`, #79). It doesn't exclude a thing's being its user's only until
   an act is over (`per_act_unique`, #83). That rule fails where others can't tell that an act is over, if permissions may turn only on what they can tell (R25, `unseen_title`, #84);
   where the end is plain it stands unless an open claim keeps its means (R13(b) with R23: `open_claims_title`, #85). Here security covers every permitted use, argued from or not (R22). For bodies that much
   follows from the need to object to what is done to one (`silent_body_protected`). For goods it doesn't: once a room is open to all, no one
   needs another to object from (`forum_frees`, #68), so title to goods rests on use, not need. There is a further ground (#125): if what others can see of a use always fits one that is only paused (F11), a rule that lets begun uses be finished
   can never open the thing before it is let go (`pause_fixed`, `lasts`). That holds as long as the user could, so far as others can tell, come back to it (`able_iff`, #134): not for one gone for good, nor for a use whose end was plain to all from the start.
   What extends security to them is that arguing finds out what a rule permits and doesn't change it (R23): whatever is secure while its user argues is
   secure while the user is silent or asleep (`blind_secures`, #70). It is enough that a permission to take what
   someone uses still holds when that robot contests it (`withstands_secures`). The rival, that arguing is an activity protected only while it lasts, is one way to make
   Murphy and Callahan's objection precise. For goods it is consistent (`arguing_only_passes`); for bodies it lets a robot be kept from ever arguing (`never_starts`), against R18.
   For goods too it has to say what ends a claim that was put. If its owner's silence does, it ends when the owner listens for the answer (`listening_ends`); if the other's walking off does, whoever is asked can end every claim (`walked_off`); and if neither does, it is title for whoever has said so once (`said_is_title`). There is no fourth way (`three_ways`, #245).
   In one model with bodies, rooms, arguing, gifts, recovery, force against a wrong and the open room, eleven such conditions are consistent, fix who may use each body
   and each room outside the open one, and none follows from the others (`fixed`, `independent`, #71). Where rooms are short, a case whose hearing would free one
   goes first, by R18′ and R20 (`freeing_first`, #72), and the way to an open room has to be open as well (`way_secure`, #73). Without an open room the other ten hold together with title everywhere (`all_owned`).
   No wider right to pass follows from need: two such rights collide even on unowned land (`at_will_collides`, #77). One can follow from
   earlier use: if first use gives title to the use made and not to the whole thing, a path walked before the land was taken stays open to those who walked it
   (`never_closed`, #80), as Hoppe (2011) says of a village's path.
   *How much one use takes.* A use bars exactly what would stop it: security (R19) refuses that much and publicity yielding only to security (R27) refuses no more (`bars_fixed`, #112). So the wish
   that others stay out bars nothing. A thing that holds several users gives title to a place in it (`whole_refuses`, #109), and a robot alone in it owns the whole exactly when every use by another
   would stop one of its own (`whole_iff`). Working every place in turn meets that (`work_fills`); a corner used is a corner owned (`corner`); a ring keeps out whoever must cross it and gives no
   title to its inside (`ring_shuts`, `inside_open`). The goods of the core, with one user at a time, are things any use of which fills them. Between its acts the owner may refuse whatever others can't rule out would stop it on its return, and nothing else (`gap_fixed`, #113): if it may come at any
   moment, a use passes that spoils nothing and gives way at once (`any_time`), and such a use never becomes a right of way (`yield_no_claim`). A use is spoiled by leaving the thing in a state in which it hasn't been seen to go on (`fit_iff`, #127), up to differences everyone can tell are idle, which are an input.
   *Why what nobody has used is open.* An impartial rule admits all or none to it (`all_or_none`, #92), so impartiality excludes every lottery and leaves "nobody may". A presumption of liberty excludes
   that (R26, `open_start_derived`, #95), and follows from R27 for whatever a robot could argue from (`liberty_of_public`, #100). A second ground names neither: a justified rule has no idle prohibition, one whose lifting
   leaves its other conditions met (R30, `tight_start`, `tight_unique`, #109). Both are premises, and whoever holds the world to be owned in common rejects them. If agreeing itself takes everyone's agreement, that view lets nobody agree (`strict_silent`, #126); with places left free to agree from it is consistent, and one robot that never agrees closes the rest (`one_missing`). An agreed lottery binds only its signers (`agreed_outsider`).
   "The needy first" breaks R25 where need can't be told and is title where need is declared (`need_unseen`, `declare_all`); where need is plain, R27 excludes it (`need_refuses`, #126), or, without R27, only R31, that a rule look at acts and not at circumstances (#110).
   *Evidence.* Where a claim's defence needs the thing itself, tenure by the act can lose it (`evidence_lost`, #90). That calls for access, and that the thing not be altered while the claim is open, and a true copy serves as well
   (`access_keeps`, `secure_iff`, #111), so it is no ground for lasting title, which rests on how acts are counted, on what others can tell, or on marks.
   *Loans and partners.* A loan moves no title (`own_stays`, #82), co-owners hold a thing together against the world (`stranger_barred`, #88), and a partner is admitted only when each has agreed (`admitted_by_all`, #108).
4. **Far goods.** For goods arguing doesn't need, `reliance` is not forced, and possession follows only if
   one rule must cover every good (uniformity). This confirms, precisely, the objection that the argument
   covers bodies and standing room only. There is a second route: a threat to a good one holds decides
   one's answer (duress), so a dialogue relies on every such good. For humans this depends on what they
   care about; for a robot that holds every good for a principal it is a duty. Given that premise (F8 with
   R10), possession of far goods follows at every length without uniformity: `duress_forces_reliance`
   shows the test then forces reliance, and `passes` and `verdict` give possession. A third route is the smallest.
   A dialogue may presuppose the means it *uses*, or only that something that would serve is left (R16). By the second
   reading a robot may be evicted from the room it argues in wherever another is free (`need_protects_iff`), so
   a critic who grants standing room reads by use. But by use every held good that can serve in arguing is protected,
   needed or not, at every length (`use_protects_iff`, `argued_from`). Use follows from the bridge's publicity
   (§9), that a justified rule permits *every* proposal of it, if proposals are counted as acts, so that arguing from two
   rooms is two proposals (R17; `publicity_by_use`). Counted by what they say, "every" is met by one permitted place, and need
   returns. The case for acts is that a performative contradiction is with the act of proposing: where each act uses something of its own, under any coarser count some rule
   passes that an act of proposing it breaks (`coarse_self_violation`). The cost is that a rule which only limits when or where
   a holder may argue is refuted too (`quiet_hours`). Bodies don't turn on this, since every act uses one (`common_protected`). Asking only for *some* proposal lets a rule take everything and leave each robot a cell to
   argue in (`cell_passes_by_need`). Which goods can serve is a question of fact (F9). Where the line by need runs
   is itself a theorem: a good linked to a dialogue's means by a chain of needs, each without substitutes,
   is protected with no further premise (`chain_refutes`); a good no chain reaches leaves the test silent
   (`unreached_silent`); and a good needed only as one of several substitutes is not protected on its own
   (`substitute_not_protected`), unless every substitute in turn needs it, as every room may need one power line
   (`whole_need_protects_iff`). Most goods have substitutes, so dependence can't reach property in
   general (`AE.Reach`).
5. **Impartiality.** Renaming the robots renames the verdict (`r_rename`), so every norm that agrees with
   the counted dialogues treats robots by what they did, never by who they are (`impartial`). The theorem
   covers rules that name a robot too: over a fixed set of robots, a norm that treats some renaming
   differently on a history where a good is held disagrees with a counted dialogue there or elsewhere
   (`impartial_fixed`, `discrimination_refuted`). Caste, privilege and sovereign rules are also refuted
   with explicit witnesses. So among norms that agree with the counted dialogues, universalisability needs
   no premise of its own: it is the rename-invariance of `r` plus that contrapositive.
6. **Answerability, characterised.** A standard is now any function from a history to the dialogues that
   count: no order, no pairwise rule, no neutrality between robots. Two conditions:
   - the self-application test: applied from a proposal on, a standard is the same standard on the
     history from the proposal on;
   - fresh start: once no dialogue counted before some round is in force, what counts from that round on
     is what the standard counts on the history from there.

   Every standard satisfying both covers each point of each history with `r`'s robot, and answerability
   satisfies both (`characterise`, `answerability_axioms`, `answerability_unique`). Neither condition can
   be dropped:
   - without fresh start, "only the first dialogue counts" passes the test (Lean `fresh_start_needed`),
     and so does "the first dialogue binds, then the later one wins" (Rust `first_then_later`, checked by
     `ae justify characterise`);
   - without the test, other verdicts survive, "no dialogue counts" among them (`test_needed`;
     `ae justify characterise`, every standard up to five rounds).

   Neutrality isn't needed: a privileged robot's standard already fails the test. So answerability (R1)
   is not a separate premise, given the test as formalised: on every history, the first holder's
   dialogue alone covers the good until it lets go (`SelfApplication`). That hypothesis is the
   possession verdict at the first holder, which is what the proposer's dialogue presupposes; the
   theorem shows nothing further is needed, not that the hypothesis is free (justification.md §5). It holds
   for any number of goods, also for standards under which one good's verdict depends on the others'
   histories (`characteriseS`), and covers goods: for bodies, the counterfactual dialogue R1 counts is part of
   `self_ownership`'s definitions.

   *Need and consent on record (#142).* These histories record only who holds a good. Let a round record anything, need and agreement included,
   and let an *account* say with which rounds a claim begins and ends. Then the same two conditions leave one verdict for each account
   (`one_each`) and rule out none (`each_meets`): an account on which a claim yields to a taker in need passes as title does, with another
   verdict (`need_takes`). First possession is singled out by two premises and not by the test: a claim ends only by its holder's own act
   (R13 with R5), and a rule looks at acts and not at circumstances (R31, `two_left`). R31 is needed only at the first taking (#143): that whoever has begun a use may
   finish it (R24) already keeps need from ending a claim (`need_cuts`), and a rule that must leave enough for those in need, and forbids nothing idly, permits every taking that
   leaves enough (`enough_only`). That proviso guards only against need present at the taking. Made safe against later or hidden need it keeps back a unit for everyone without one
   (`all_without`, `untold_need`, #151). We keep R31, by choice.
7. **Persistence, from openness.** That a dialogue stays in force until its robot lets go (R4) is not
   settled by the test as it stands. With pauses in the model, all 256 local lapse rules pass it, among
   them lapse when the robot stops arguing (Murphy and Callahan's "only while arguing") and lapse when
   another takes the good (possession as title) (`ae justify openness`). Openness is the reading that a
   claim stays open to criticism until withdrawn, and that its proposer answers with the means it argued
   from. With letting go as the withdrawal (R5), the proposer must keep the good until it lets go. In
   Lean, for any lapse rule in force where it begins and lapsed by letting go, openness and fresh start
   give `r`'s verdict (`openness`, `r4_unique`). As formalised, openness is exclusive cover of the first
   holder until it lets go, for the lapse rule in question; the gloss above is a reading of that formula:
   - a lapse before letting go fails openness;
   - a lapse after it fails R5;
   - without openness, "in force only where it begins" meets every other condition, and its verdict is
     possession as title (`openness_needed`).

   Bodies don't need R4: a dialogue that could have begun at each round protects the body then. What
   depends on openness is property in goods over time.

## 4. Force

With degrees of force (nothing, restraint, threat, strike), the presupposition must say what an aggressor
can object to. Under the reading that it can't object to force up to its own act's degree, and the reading
that one may resist being silenced (enforceability), proportionate defence is the unique standard that
passes the test and is enforceable, at any scale of force and for any number of robots (`window`,
`proportionate_onlyN`). Forfeiture of all protection fails the test; no force at all is unenforceable.
Excess force on a body (beyond the act's degree) is refuted under every duration of the exemption
(`excess_fails_lasting`, `excess_fails_settled`). In goods the split differs: a surcharge, more than the
damage, is refuted under R7 and R7″ and passes under R7′ (#17, #35); force after the act up to its degree turns on that duration, as follows. Kinsella's estoppel (1996b, 1997) licenses force proportionate
to the act after it has ended; whether that is consistent turns on how long the exemption lasts. If an
aggressor can't object to force up to its act's degree only while it acts, proportionate defence is the
only rule that passes and is enforceable, and estoppel fails on that reading: an aggressor that restrained once and
then stopped may object (`now_unique`, `estoppel_fails_now`). If the exemption lasts, estoppel passes
too, and the test alone selects nothing between it and defence (`lasting_not_unique`). One claim about action does: if force
against an act falls first on the act, and only what goes beyond it on the rest of the body (F10), then a reading passes exactly when it
takes no more than the act (`clean_iff`), and late force and late restraint take what isn't the act (`lasting_spills`, `restraint_spills`; #94).
That moves the premise rather than removing it: proportion is then a claim about what force takes. And where the act shares means with the
aggressor's own dialogue, as it must if the whole body argues, one reading is still needed: what an aggression engages isn't protected while it
engages it (`whole_body`, `except_exact`, `lasting_rival`; #107). Enforceability asks for some such reading (`enforce_opens`), and a narrower one passes too:
necessity, only the least of what the act engages that stops it (`need_stops`, `wide_spare`; #116). We adopt the narrower (R29, #118), so the act's degree is a ceiling, not an entitlement. Most of it needs no
premise made for defence: if a forbidden act changes no permitted use (R21, which also lets title outlast a taking), a victim with no way left but force may use some (`some_force`). The attacker keeps its arguing by stopping, so only its arguing while attacking loses
protection (`both_iff`, `attack_unshielded`, #160). The road from objections gives the same limit in time (§9, #196). Killing follows as well, for a grave wrong that nothing less stops, since whoever does only what it may is never killed (`lethal_only`, `both_keep`, #162). How grave the wrong must be doesn't follow from this (`no_ceiling`), but from two premises already in use, that nobody is deprived of what it argues from (R18) unless every choice deprives someone (R20): killing is only for a wrong that would deprive someone of arguing, never for goods (`lethal_ceiling`, `goods`, #164). Whoever seizes another's body leaves it open where that will end, and the doubt is its own, so the victim may treat it as deadly; a thief of goods alone doesn't (`open_only`, `thing_and_body`, #166). Compared kind by kind, force may take no kind of loss that counts and that the wrong wouldn't cause, which is R7's bound where kinds come in one order (`proportion`, `up_to_degree`, #167); we count what no goods can answer, so a thief may be held and not maimed. What force takes from somebody is what it would have had without the forbidden act that is being stopped (#236, #237). So a starving one may be kept from another's bread, which puts it back where it would have been (`put_back`), and may not be shot for it, which takes the time it still had (`shot`). Only that act is left out: to leave out old wrongs too would make an outlaw of whoever lives thanks to one (`outlawed`). *Who may refuse:* whoever tells the loss with the wrong already done. Then somebody that starves may not be stopped (`starving`). That contradicts nothing, but a wrong gets its doer a protection it hadn't before (`got_by_wrong`), and an offer to sell then counts only up to the owner's loss, which is a cap on prices (`fair_only`, #235). The price of our measure is that somebody may starve beside a full store, and its owner has wronged nobody. We know no argument that shows this to be wrong without a premise about need, since what any norm for all must be like fits need and title alike (`proves_neither`, #238). For the same reason it doesn't show that need doesn't count: that is R31. Nor does killing one that has no choice (`no_choice`): a danger that has done no wrong may be held by the least that works and never killed, at the price of its victims where that isn't enough (`blameless_only`, `price`, #163). In doubt a
defender may take up to the least known to be enough, and otherwise a milder option rules out a stronger one only if it does as well in every way things may be, for the defender too (`sure_rules_out`, `never_undefended`, #171). It is judged by what could be told at the time (`doubt_widens`, `known_narrows`).
Before any of this comes whoever has no part in it. It made none of the doubt, so whoever acts at its cost must be sure to leave it no worse off than the attack would (`must_be_sure`, #174). A victim may then defend itself exactly where something that is clear
of others in this way might work (`defended_iff`). The price is high: an attacker in a crowd may often not be shot at. People can agree beforehand to take such a risk for each other. The fullest case for the lasting
exemption is Kinsella's (1992, 1996b). His argument has the form of our test, was there long before it, and agrees with it on defence, on proportion and on who may be met with force. By our
premises its three steps on time leave both readings standing, his and ours: a change of mind admits the act was wrong, not that force
after it is permitted; a norm's sanction can be defence and restitution, which is enforceability; and the
exemption ends with the act, not with a moment (literature.md KE4–KE6). What would select it is the premise
that an act states its author's view and binds it later, a ground for R7′ stated for acts; the model encodes
R7′ as a reading (`PassesLasting`). Encoded too, the ground decides nothing alone: an act's claim that lapses
as a dialogue does under openness, when its author lets go of what it used, gives exactly the exemption
while it acts, and only a claim that never lapses gives the lasting one (`ae justify force`). Rothbard's "two teeth for a tooth"
and excess force (beyond the act's degree) fail under both (`ae justify force`). So does an outlaw rule, under which a robot that has
struck may be struck at any later time: it is estoppel at the top degree, refuted under R7 and consistent
only under R7′ (`outlaw_fails_now`, `outlaw_lasting`). A threat may be answered with a threat, never
a pre-emptive strike (`threat_answer`), and against a robot that has done nothing no force survives,
whatever it could do (`capability_refuted`). A threat lasts as a mere threat until its author refuses to stand down. If whoever stands down when asked is to be safe, and nobody is to be left
helpless, one rule is left: strike only one that is armed, was asked, didn't stand down, and can't be stopped by less (`stand_down_only`, #146). We add an exception where waiting for the answer would clearly
cost a life (`hurry_only`, `hurry_price`, #150). A threat in words alone, to take a life later unless something is handed over, is no ground to strike (`later_isnt_now`), but we read it as an attack begun, so its author may be held while it is open that it will carry it out (`held_while_open`, #176). The danger must then be the other's own doing. If its being permitted to strike counted as danger, two that mean no harm might each strike (`fear_feeds`). Prudence agrees: in the engine, a society whose units strike
first under uncertainty fails in every scenario (kernel.md §9.3). A wall that threatens no one is never
an aggression. A counter-threat kept up after the threat ends is one under R7, so an armed peace that never
stands down is just only under the lasting exemption (`ae justify force`, deterrence; `armed_peace_lasting`,
`armed_peace_now`, every length). Read proportion as a bound over time, so that the force an aggressor
meets, summed, is at most what it used. Then, with enforceability, proportionate defence is again unique,
and estoppel survives only as defence deferred (`sum_unique`, `estoppel_fails_sum`). That reading is not
forced by the test, so it narrows the duration convention without settling it. Each wrong is answered once: an act that takes in answer
needs an earlier wrong by its target to the one it is done for, answers never come to more than the wrong (`right_iff`, `never_over`, #114), and where each side claims to answer
the act before, the verdicts alternate, so a feud has a first wrongdoer (`feud`). Defence needs no declaration (`stop_right`); whose claim is met has to be named only where one
acts for another (`acts_dont_tell`). What is owed is the victim's loss with the taking left out of the
record: the thing with its growth (`fruits_return`), and a like use for as long as it was withheld (`rounds_kept`, #115). Where the loss hangs on choices never made, no amount is both never a surcharge and always
enough (`both_iff`), and liability up to the damage permits only what is lost in every course (`certain`): a hoped-for sale adds nothing (`hoped_sale`). More than that takes the wrongdoer's consent, by handing
the disputed part to an arbiter beforehand, since a promise to accept a verdict doesn't bind by itself (section 5). It has a reason to only as far as closing the matter is worth something to it, as when others won't deal with it meanwhile
(`agrees_upto`, `whole_iff`, #120); an insured sum needs no verdict (`agreed_sum`). Title, uses in the meantime, claims, answers and force hold together in one
model (#117) once one clash is settled: a debtor and its creditor can't both be secure in the same place, so the debtor gives way until the claim is used up (`debtor_waits`, `books`, `right_safe`). Liability has a ground: on every other rule either someone who did no wrong bears part of the loss or someone
gains by it (`falls_on_doer`, `else_innocent`, `else_gain`, #124), though it takes entitlement to be to rounds of use and not only to a thing. Harm to a body can't be answered from the wrongdoer's
body once the act is over (`no_body_answer`, #119). If liability is read to cover it, what is owed in goods is the cost of the cheapest remedy that gives back or stands in for what was lost (`owed_exists`); what nothing gives
back has no certain price (`beyond_repair`, `no_price`), so for a death the certain loss may be nothing. With two goods, restitution in kind is required, and seizing an
aggressor's other goods while it withholds what it took is consistent if the exemption covers its goods.

While it is open whether an attack on a life is over, holding its doer is still defence (`hold_only`, #169). The doubt has to be one that the holders can't settle: if they tie someone up and go away, nobody looks, and the doubt is no longer the attacker's (`nobody_looks`,
#173). Going away doesn't end their part in the hold, so they have to see that it is let go in time (`in_time`), and may leave it otherwise only if it attacked a life and nothing else keeps them as safe (`go_only`).

Together these rules come to five questions (#177). Is nobody uninvolved left worse off? Is there something to stop: surely now, or, for a hold, perhaps only paused, if that doubt is of the attacker's making? Does the force take no kind of loss the danger wouldn't?
Does nothing milder do as well? And is it not to be killed for what is surely not its own doing? Written one by one, nine pairs of the rules clashed, in 17 of 576 cases, and three repairs end that (`clear_clash`, `own_clash`, `hold_clash`); none of the questions is idle (`none_idle`).

Another duration ends the exemption when the aggressor settles, its victims made whole or pardoning it
(R7‴), and after the act covers restraint only. That cap is part of the reading, not a result: the test
doesn't select it, and uncapped, late force up to the unsettled degree passes as well (`cap_not_selected`). For attacks on a life the
same cap has a ground without R7‴, as just said (docs/open.md, 012).
It lies between the other two (`settled_nest`). Under it an aggressor may be held (restrained) until it settles,
and nothing more: incapacitation passes, a later strike is refuted, and so is late force for good once it
settles. Defence and incapacitation are both consistent, so nothing is selected (`settled_not_unique`). A
mistaken custodian is itself an aggressor, whatever it believed, and is held to the same rule. The test alone passes
all three durations, so without F10 an a priori model must still choose. Common ground, the answer every reading
permits, wrongs no one where the wider reading only permits more. If the wider reading makes the answer
owed to the victim, a premise about that reading, then unless the aggressor pays or the victim pardons,
common ground leaves the claim standing, and every resolution leaves a wrong under some reading
(`owed_dilemma`). A stated premise, the aggressor's risk (R15), puts that wrong on the aggressor, no further
than restraint until settlement or liability up to the damage. Its grounds are that every reading agrees
it aggressed and that it alone could have avoided the dispute. They show that the presumption protecting
the possibly innocent has nothing to protect, not that the aggressor is liable to the disputed answer, so
R15 stays a premise (premises.md #53; its cost in `ae variation mixed`). It needn't be a separate one: that a wrong changes nobody's entitlement but
its doer's, which carries liability, gives R15 and its bound if it holds of doubts as well as losses (`kept_iff`, `widest`, #179). A weaker test over resolutions, that
no robot innocent under every reading bears a wrong under any, forces R15's verdict exactly where an answer is
owed, over every resolution, and leaves the rest open (`passes_iff`). Where the act itself is disputed
there is no common aggressor, and contracts settle it for those who sign them (`covenant_never_grows`).

Compensation for a good the aggressor destroyed comes after the act, so it is refuted if the exemption
ends with the act (`ae justify compensation`). It doesn't need the lasting exemption, though: a liability
reading (R7″), under which the exemption lasts for the aggressor's goods up to the damage, permits
compensation and still refutes a surcharge in goods. On a body that reading is R7, since force restores
nothing. Whoever holds compensation owed gives up R7, and the choice left is between liability and the
lasting exemption. Reading an unpaid debt as an act that continues doesn't derive either: on a body it
turns R7 into until-settlement without the cap, and with payment final the goods rule coincides with
liability by definition, which the runs check in the code, not in the argument (premises.md #54; open
questions 011 and 012). Whose force an aggressor can't object to is settled while it acts: anyone's,
since otherwise an aggression on a robot that can't answer can't be stopped. After the act, whether a
lasting exemption is against anyone (so strangers may use force after the act, up to its degree) or the victim only (Rothbard) is a
convention (`ae justify strangers`). Dominiak, Wysocki and Wójtowicz (2023) argue for anyone from
estoppel; the model reaches anyone while the act lasts from enforceability alone, and leaves the scope after
it open. Their referee's worry, that the first to answer after the act exhausts what the victim could answer or forgive,
is the summing problem: one responder at a time passes, the victim first being one such rule. An aggression's degree may count its consequences (a taking of
sustenance that silences its victim graded as a strike) or not; a need can't count as an aggression
(`ae justify consequences`).

## 5. Contracts

- **Delivery.** A delivered gift passes title; title by declaration and voluntary slavery are refuted.
- **Credit.** Whether title passes on delivery or on payment is a convention: both readings pass the test.
- **Promises.** A promise of a future good is refuted as a source of title under the physical reading of
  letting go, and also under the title-transfer reading of Rothbard (1982) and Kinsella (2003): read as
  letting go when due, a promise abandons the good, so the promisee gets it only by taking it up first. A
  contract binds through what was delivered and retained, never through a claim on what the promisor
  still holds.
- **Without a contract.** Strangers owe each other the core all the same: no force on whoever may argue, respect for holdings, repair of certain losses. Property can't begin with a contract, since a contract
  hands over what its giver owns (`contract_needs_owner`, #146). An agreement needs someone able to take an objection to what it claims. That is told by conduct and not by what is claimed, or two
  opponents might each silence the other (`silence_both`, `creed_excludes`, #147). Nor does anyone owe anything over what it had no part in, by an act, its word or a thing it keeps (R31, #155). So nobody owes for a disaster,
  a duty of everyone to answer wrongs has to be agreed to (`everyone_fails`), and neglect counts only when it is wilful and one had a part (`neglect_only`). Someone aboard another's ship by the owner's act, or by nobody's, may be put out
  only where it can live, unless it is a danger (`put_out_only`, #157), as a stowaway is whose breathing costs the others their lives (`air`), and a child or a passenger is not; who pays goes by whose act brought it there.
  *Whoever came in by its own act without leave* is another matter, and here our rules contradicted each other. An empty room may be used by whoever gives way when the owner comes (#113); a castaway that would die outside can't be made to give way (#157); so it might not enter, and that would leave it to die for the sake of nobody (`circle`, #246).
  To mend it one of four rules has to go (`each_breaks_one`). We let go the one that protects whoever came without leave: it may be put out if that surely leaves it no worse than if it had never come (`put_back_the_same`, `mended`). So a castaway may live in an empty room until its owner needs it.
  The same holds for a child, but not for its guardian, and not where somebody there would take it in (`fair`, #247). *The price:* one that did nothing wrong may be put out to die, though it had some days by it. This is a choice, and the proof only shows what each of the others would cost.
- **Conventions together.** Ten of the conventions, put on one history in all 1024 combinations, show three faults: a buyer pays for a title that has gone, a partner answers for a wrong done to itself,
  and a stranger's theft counts as collecting. Three repairs end them: such a price goes back, no one answers to itself, and only one's own claim is set off (`ae justify together`, 3 robots, 5 events, #153).
- **Fraud.** Whether a gift obtained by a false statement lets go is a convention: both readings pass the
  test. Deception uses none of the giver's means, so fraud is implicit theft (Rothbard 1982; Kinsella
  2003) only if the parties read consent as informed. Then the giver may take its good back, and nothing
  more.
- **Capability.** Whether consent can give away the means to argue (sustenance) is a convention; the body
  can never be given. Need gives no title against a holder.
- **Necessity.** A robot that never held sustenance has no claim to another's, whether the other holds
  the last unit or a surplus. The one reading that would give it one, that withholding the means to argue
  prevents an argument as force does, fails the self-application test: a robot proposing while it holds
  sustenance, and standing on all it holds, can't be guaranteed it against a needy robot's claim begun at the
  same moment. This holds at
  any length, for any number of robots and units, and whatever rule settles which simultaneous dialogues
  count: if the needy robot's claim counts where the proposer holds every unit, the test fails. The only
  escape is a rule under which need yields to possession, and then the reading adds nothing
  (`omission_dilemma`, `guaranteed_excludes`). That a robot which never held a unit is never entitled to it
  is proved at every length too (`never_held`). The needy robot's claim and the holder's
  dialogues conflict exactly when the latter stand, together, on every unit (`omission_iff_room`): always for the last unit, and for a surplus
  if they presuppose the particular units held (R11, R10, or R16: each dialogue the unit it argues from). On
  Gewirth's side, rights rest on need, and where units are substitutes need asks only for some unit. Read so,
  a duty to give from a surplus can be met after every history exactly when there are at least as many units as
  robots (`some_unit_iff`). "Met" means access: each robot in need may use some unit, and one unit open to anyone can serve several. The theorem
  doesn't give each a unit to consume. The price is lasting title, to any of the units: whichever one a rule calls the holder's,
  the needy robot may take that one, and the rule must then move it, though its owner let nothing go
  (`no_lasting_title`). So, in the model, Gewirth's surplus and the bulk of the holder's property can't be told apart in advance. That is proved for two units, and it
  speaks of rules that meet the claim by a unit already held; a social minimum provided otherwise (from what no one
  holds, or by limits the holder agreed to) isn't covered. Need caused by another robot's lawful act gives no
  claim: a duty on the robot whose first appropriation left the needy none (the Lockean proviso's case), or
  on the robot that took up what the needy let go, read as prevention, fails the test in the same way.
- **Body parts.** Taking out a part arguing doesn't need (a kidney) uses the body, so self-ownership
  forbids it with no premise about goods; a part already out is a far good (§3.4, ledger #4).
- **Joint ownership.** Two robots that agree to own a good jointly gain no joint title. A co-owner's right
  to use or take the good its partner holds is refuted, whether the agreement lets the good go or not: the
  holder can argue from it anew, as with a binding promise. What they can share is use by delivery.
- **Labour.** Working on a good uses it, so a labour theory of acquisition adds nothing to first
  possession. The two differ only on abandonment: whether dropping a good one worked on lets it go. Both
  readings pass the test, so that is a convention (C7), and the premise that dropping lets go (R5) is a
  choice the test doesn't force.
- **Imposed gifts.** Whether a gift needs its receiver's acceptance is a convention. Acceptance protects
  the giver, which may recall the good, not the receiver, which under delivery simply drops an unwanted
  good. For a burden, a good that costs its holder, the receiver's consent is required if an act that
  leaves another's body unable to argue uses that body (R14). Then an imposed burden may be returned to its
  imposer. Whether a holder answers for a hazard it didn't contain is a convention (`ae justify burdens`;
at every length, `consent_test`, `consent_enf`).
- **Forced sale.** A taking paid for is refuted, whatever the price: under R5 a holder lets a good go only
  by dropping or delivering it. Its reading passes only by counting being paid as letting go, which gives
  up R5, as title by declaration does. So a price for non-users instead of a veto (Steiner's equal shares,
  a rent on held land) needs R5 rejected.

## 6. Institutions

- **Disputes without an arbiter.** The possessor keeps a contested good: a contest is a claim, and acting
  on it is force whose burden of proof is the claimant's. Abandonment on conflict is refuted, as is a
  registry as a source of title: a registry records title, it can't make it.
- **Three parties.** A buyer in good faith gets nothing from a thief. An arbiter's ruling and a majority's
  vote make no title, for held goods or unowned ones: the voters don't stand on the good, so their
  dialogues presuppose nothing about it. This answers the discourse-ethical route to democracy for
  property. Arbitration binds by escrow and delivery, and its rulings find facts.
- **A shared ledger.** To show whose a thing is, a ledger needs first uses, and each letting go and handing over signed by whoever did it; it may miss every taking (`signed_enough`, `unsigned_short`, #158). It is evidence
  and not title. If nobody can sign in another's name, no number of liars moves what is somebody's (`lies_move_nothing`, #159). A first use and an accusation need the word of others, and more of them than may be lying (`false_claim`,
  `witnesses_sure`). A duty to come to others' help binds those that joined, as far as the deposit they handed over. Banishment by name can be dodged by a new one, and by body can't (`honest_name`, `by_body`).
  Witnesses that go by one source count as one: a claim is sure exactly if no choice of as many failures as may occur reaches every witness (`known_iff`, `shared`, #172). An entry shows the key and not the hand, so none tells an owner from a thief with its key
  (`key_only`, #175). What helps is to ask for more keys than one theft gets (`how_many`), and a notice that stops a key from then on and doesn't reach back (`after_notice`, `reaching_back`).
- **Evidence in others' hands.** A claim outlasts whatever others do (`outlasts`), but nobody without a part in it has to show or keep evidence for it, or anyone could freeze another's things by a claim (`freeze`, #170). Where a wrong destroyed the evidence of what was lost,
  either destroying more pays or a liar gains (`destroying_pays`, `liar_gains`). We take the victim's word, as far as others can't rule it out, since the wrongdoer made the doubt.
- **Too little to pay with.** A debtor can't put its goods out of reach by passing them on: the claim goes along, so far as what it keeps doesn't cover it (`passes_least`, `never_lost`, #129). Claims on too few goods are met in the order they arose, the only full
  division in which a later claim takes nothing from an earlier (`turn_unique`, #136).
- **Letting go.** While it is open whether an attack on a life is over, its author is let go only if the victim or its heir agrees and nobody else is put at risk without warning (`release_fixed`, #135).
- **Pain.** The victim's word on what a harm was worth has no ceiling (`no_ceiling`, #178); its word on what hurt and when has one, the cost of relief (`word_bounded`). So we take the second, and count relief for each round it hurt, or waiting would pay (`waiting_pays`, `waiting_never`).
  A death ends the rounds, and can cost less than maiming (`killing_cheaper`).
- **Threats.** A robot threatened into a taking answers for it unless one reads a threatened act as its
  threatener's (duress); under that reading the threatener answers and the hand is excused. Either way the
  victim may take its good back from the hand. Exactly the threats to do what one may not do void a handing over, so "or I won't deal with you" voids nothing (`void_only`, #176). A ledger's entry doesn't show the threat (`same_entry`); a delay before it takes effect does if it
  outlasts the threat (`outlasts`).
- **One that can't be asked.** By the rule of leave, pulling an unconscious person out of the water is a wrong, and to be sure that it would agree is too much to ask (`sure_saves_nobody`, #181). We read what leaves it no worse off than
  being left alone, however things may be, as not done against it. Then it may be helped, by the least that does, for its own sake and not against its word (`unasked_only`, `own_sake`). Nobody has to help.
- **A "no" in panic.** To doubt a refusal because of what it refuses leaves no refusal (`content_empties`, #186), and to ask that it surely be one's word leaves none either (`sure_word_empties`). A clear word binds (`answer_ends`). An unclear one is no bar, but wherever it may be
  one's word the danger must be there (`cry_iff`), and it neither gives leave nor takes back what was said clearly (`unclear_changes_nothing`).
- **Robot, drone or good.** Whether a thing can argue as it is, and whether it may some day, leave three kinds (`only_three`, #188), and no rule does with two (`two_fail`). A child is a drone: its word binds nobody, and its guardian decides and answers for what it does
  (`falls_on_guardian`). The guardian may choose whatever doesn't risk a lasting loss for nothing (`keeper_only`, `idle_harm`, #187), and others may step in exactly where it chooses otherwise (`step_in_iff`). Guardianship is taken on (`willing`); a breach ends it, by a reading, after which whoever takes
  the drone in has it (`rescuer`). What a breach owes, into the drone's trust, is the least for which somebody accepts it (`least_ask`, #189), paid as care is given (`by_the_round`), so no penalty is needed. Where only one would take it, that is what it would do it for if nobody had to pay, or the debt would feed on what is asked (`feeds_itself`, `apart`, #225). Put together with the rules of force these clash in four pairs, and with three repairs in none (#190): a guardian may stop just what anyone may (`as_anyone`); on a doubt a drone may be taken out and given back (`out_or_for_good`); and whoever sent a drone is stopped before the drone is harmed (`order_only`), as far as that one may be: otherwise the drone would be spared for a means nobody may use, and nobody could act at all (`dead_end`, `way_left`, #250). A drone may be held on a doubt, as a rolling car may, and is never killed (`drone_on_doubt`, `drone_never_killed`).
- **Mere danger.** To stop what may harm only once that is sure is to wait for the harm (`sure_waits`); to go by any doubt stops everything (`any_doubt_stops_all`, #182). We let the doubt fall where it can be made good: a danger may be stopped by what
  can be undone, at the cost of the one who stops it, for those that didn't agree to it (`stop_only`). It is the comparison that bounds force, with what may come counted (`falls_there`, #183); to count only what is sure would also excuse a stop that may kill (`sure_both_ways`). Whoever keeps a danger that is no less can't object, since "mine may stay and yours must go" fits no impartial rule (`conduct_iff`, #184); so where all put the like on each other, nobody may be stopped for it (`all_alike`), and whoever gives its own up may ask again (`give_up`). Nobody is held for being thought dangerous.
  Put on one situation with the five questions on force, these rules clashed in 17 pairs; with six repairs none does, and on a doubt nobody made by a wrong no person is touched for being the danger and whatever is done can be undone (`doubt_only_undoes`, #185).
- **All of it in one table.** The contradiction over the empty room had stood since #237, since each joint check asked only some of the rules. So every rule on what may be done to somebody, or to a thing, is now written once and asked of all 9536 cases ([rules.md](rules.md), #248). That showed one more clash. An owner might take its bread back unless the other would *surely* die, and might put somebody out only if it *surely* was left no worse.
  Amended, one measure is left: however things may be, an act takes no more than it saves. So where only goods are at stake it has to be sure that the other loses nothing that counts (`goods_alone`), and one way things may be is enough to bar it (`may_bars`). In each case some rule speaks, and no two disagree. Where an act touches several, "would nothing milder do?" is asked of the whole choice: asked of each, each could point at another (`each_barred`, `some_choice`, #249). That the rules can stand together doesn't show that they are right.
- **Dead ends, and a second attack.** A step that surely ends in breaking one's own norm breaks it already, and a duty asks no more than one can do; so none of the rules leads to where every act is wrong (`way_on`, #253). What only *may* end so is no breach, or anybody could bar an act by threatening to spoil it (`veto`). An attacker that attacks again after it was let go isn't let go on those terms a second time (`once_each`, #259). What holding costs decides between ways that are as safe, and never whether to let it go (`always_freed`).
- **Alliances.** Alone, all fall to whoever is stronger than each (`one_by_one`, #261). A power over all can send no more than an alliance to which all come (`no_stronger`), and a deposit makes them come (`deposit_brings`). Must one alliance win, as Nozick thinks (1974: 15–17)? If they fight over members, yes (`winner_takes`, #266). If they only keep attackers off, any that is large enough is steady (`enough_is_enough`). Whoever wants to be safe from the largest needs two of equal strength, or three (`none_over_the_rest`). Which of the two holds isn't shown.
- **Firms.** Limited liability is a credit term toward creditors and refuted toward victims, where it would
  make taking pass title. An owner never answers for its robot's unordered act; the author of an order
  answers under the reading that an order carried out is its act. A partner in a common project answers
  for the other's unordered act under the like reading that the project's acts are each partner's, and
  never once the project is over. A firm outlives its officers. Whoever orders, hires or incites needn't be left to a convention: if one that acts through an unknowing hand does
  the act itself, everyone that chose a loss owes the whole, and the victim has it once (`each_whole`, `both_cover`, #180).
- **Fiduciary robots.** A robot acting for an owner keeps its autonomy; the owner's link runs through
  delivery and estates only. Its instructions are proposals; gifts without its authority pass nothing,
  and extortion is a case of that.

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
  deters, and under liability (R7″) it needn't be a surcharge: if what enforcement cost the victims counts as damage
  (a premise), they may recover it, which deters a D that acts for free once it exceeds p/(1−p) of the gain (0.5–1.9% with a tenth missed).
  Beyond the damage a loss is a surcharge, which only the lasting exemption permits. A D with nothing to pay
  is left to certainty, and to incapacitation until it settles (#52).

Two more concern the limits of defence (kernel.md §9.6, §9.13):
- A unit that stopped another on evidence it can no longer prove lets it go. Innocents still stopped at
  the end fall from 3.00% to 0.17% of scenarios where violence is observed, and from 11.69% to 0.60%
  where observation is private. Missed aggressors don't change: revision repairs harm to innocents, not
  what the record never saw.
- An aggressor that grows by taking what others hold is stopped in every scenario, if all units answer at
  once, exactly when it starts no more than two below their joint strength. Each taking moves the margin by
  two. Each round of delay costs two more, and defence by the victim alone loses to any aggressor stronger
  than one unit. So the assumptions that force works and that aggressors are few are one condition: the
  defenders together outweigh the aggressor by more than it can take before they answer. Lean proves the
  threshold for any strengths and any delay (`AE.Dominance`). Anyone may defend
  (section 4), and that is what keeps it.

## 8. Earlier replies, made exact

The model doesn't only answer critics. It also builds on those who defended argumentation ethics before it, confirming
what they argued and naming the premises their arguments rest on. Eabrasu (2009) replies to the critiques of Terrell (2000), Godefridi (2004) and
Murphy and Callahan (2006). Each of his replies holds in the model, but each rests on a premise it doesn't
name (literature.md):
- against conscription, that the contradiction concerns the conditions of a claim, so absent persons are
  covered: this holds given that counterfactual dialogues count and that dialogues don't lapse (R1, R4);
- against "faith, not logic": the uniqueness is proved, but from R1–R3;
- against the slave who argues: his reply turns on whether a coerced act is its author's, which the model
  finds to be a reading (duress) and not something arguing forces (ledger #25);
- that universality and the criterion of membership are separate questions: for beings that can argue,
  the model needs no criterion. A norm that treats one robot worse than another in the same position is
  refuted, because the verdict commutes with every renaming of the robots (`impartial`). Only the boundary
  of who can argue is left, which the drone results address.

Where Eabrasu leaves force after the act to a separate theory, the model decides it given a reading of the
exemption's duration (section 4). Van Dun (2009) lists the alternatives to self-ownership two arguers
might consider (each owns itself, each the other, one both, both both, no one either) and finds only
self-ownership "argumentatively robust"; the model makes his list exhaustive, every norm of the model's form (who may use each resource after
each history: one robot, anyone or no one) over every history, and the conclusion a theorem. It parts with him on outlaws: forfeiting all protection fails the
test, while proportionate force to recover what was taken is permitted for as long as it is withheld.

Slenzok (2022, 2026) gives a full recent defence, and this model owes several of its questions to it. He reads argumentation
ethics as a theory of conflict-freedom, grounded in Apel's indefinite community of arguers. That community is what the
model calls R1: dialogues never held count. Here R1 isn't taken from a theory of truth: for a good, it is the verdict of every
standard that passes its own test and starts afresh; for bodies, that a dialogue prevented by force counts is part of
the definitions. Slenzok points out that consistency alone would allow one person to own all mankind, and that
the universal community is what forbids it (2022, p. 59). The model bears this out: one decision-maker for
everything is refuted, for any number of robots ("sovereign", ledger #23). His ventilator example, a right to care for
two patients with one ventilator, comes back as a result: when withholding counts as prevention, no norm survives
(ledger #26). His reply to the slave who argues, by way of Hohfeld's correlates, holds once two further cases are
excluded, a right that is no one's and one that is everyone's, which the model does; freeing the slave after the debate
needs R1 and R4. Two questions he raises have answers here: joint ownership by agreement gives no title
(ledger #28), and labour differs from first possession only as a convention about abandonment (ledger #29).

His 2026 chapter removes a circle. Libertarians often define freedom and aggression by property rights and then
defend those rights by freedom and non-aggression. He defines both without saying which rights they involve, and shows separately that the
libertarian ones qualify. The model has the same order: its test mentions no property and no aggression, and
selects among rules that include their rivals. He marks one step as needing more work, that libertarian rules are the only
ones free of conflict. The model proves uniqueness from a different premise, what arguing uses, and not from
conflict-freedom, which it has no need to assume. His own route can be tested as well (ledger #61). For bodies it succeeds: with three
robots or more, any universal rule that gives each body one decider, the same after every history, is self-ownership. For goods, freedom from
conflict isn't enough, since a law that forbids every use is universal and conflict-free. Nor does it say what follows a theft, since
it speaks of what happens when all obey. Three conditions complete it: a free good may be taken up, a holder may go on holding,
and no claim ends by another's act. They have to hold after wrongs too, not only while all obey: otherwise a law may close a freed
good to everyone once any wrong has been done (`closed_differs`). Universality does no work for goods beyond opening an unclaimed good to
all if to one. The conditions belong to freedom, which he puts beside peace among the norms of argument; the third is close to
the Kantian independence he adopts. With them, the model's law of
first possession, for one good, is the only one after every history (`law_unique`). The formal notion of conflict, two robots both permitted to hold
a held good next, is the model's, and he may mean another.

Kheir (2023) states the use–ownership gap most sharply. A right to use that lapses when possession does
(Bob moves into Alice's house while she travels) meets every condition Hoppe and Kinsella name. In the model
that rule is one reading of letting go: losing hold, not releasing. With release (R5) and openness, a
holder keeps a good until it lets go (§3.7, ledger #33); with losing hold, possession as title passes. So the gap is
exactly R5. Kheir bridges it through arbitration, which he argues presupposes that future use can be
controlled. That premise does the work openness does here, for argument in general.

**Where Gewirth and Kant part from the model.** Both were read for a contradiction that would rule them out, and neither falls to one.
*Gewirth* agrees on the body. His duty to rescue "at no comparable cost" (1978: 217–230) is consistent (`it_holds`, ledger #214). It is strained where the cost is counted: each time anew, it takes everything in the end; in all, it is due to one and not to the next in the same need (`each_or_all`, `next_one`). Nor can he ground it in what a rational agent agrees to, since then no duty
is against anybody's will (`agreed_anyway`). Of the 256 rules on who has to help that ask about a part in the danger, a comparable cost and whose fault it is, what openness needs leaves four, his and the model's among them (`both_pass`). R31 decides (`acts_decide`).
*Kant* (1797) holds that one will alone binds nobody else, that a first possessor is wronged if disturbed before there is a state, and that wills are united only in one. Those can't all be true where there is no state (`one_will`, #216). He mends it by the idea of a will that is to be united, and then a state secures what each has and changes nothing in it (`idea_binds`): his law of goods is first
possession until all agree. The two part on three things. *Joining a state* (#217): strangers can't be sure of each other, so they may be made to join. That asks for one state of all (`one_state`, `chain`), or, if any state will do, for nothing, since each may be its own (`own_state`); and whoever judges every dispute is a party to some (`final_judge`). *Taxes for the poor,* because whoever lives in
a state has submitted to it. But what one is bound to by agreeing, one wouldn't be bound to had one refused; where it is bound whatever it says, it isn't its word that binds it (`no_way_out`), and to make leaving one's own land the price of a no is to treat the land as the state's. *Punishment* (#218): every crime is to be punished, and never as a means. Force is right, he says, as the hindering of a
hindrance, so both hold only if every crime leaves something to stop (`both_only_if`). As a principle of its own punishment is consistent (R7′), and he states it without deriving it. For whoever claims its rule to be right, openness excludes punishing a body, as nothing its target does from then on would end the force (`late_unheard`).

Three recent defences each keep one normative step, each at a different premise of the model. Dominiak (2023)
puts the contradiction in Hohfeld's terms: the act of arguing presupposes the proponent's duty not to
interfere, the denial's content its liberty to interfere. The duty follows only if the "ought" is moral,
which he takes from its grounds: that is the model's bridge (§9); and his step from the proponent's duty to every duty-bearer is R1's
counterfactual clause. Theodoro (2026) rests on a duty to argue given the end of justifying, and his step
from the body to external goods is uniformity (ledger #4), a premise the model names separately and traces to use (R16). Kinsella's own defence of estoppel against the
time objection (1997), that responsibility for an act stays imputed, is the lasting exemption argued for;
imputing an act and exempting its author are different things.

**Forfeiture, put as strongly as it goes** (ledger #220). Each argument for force on a body after the act was asked what it gives by itself. *The wrongdoer can't object:* the blow then rests on a view that whoever strikes holds to be false (`false_ground`); others can object (`another_says`); and if only the target's record counts, what clears its victim clears a thug (`whoever_strikes`).
*It condemns its act now, so it admits what it deserves:* it admits a wrong, and that force after it is right is a further step. *It agreed by its deed:* leave to use a body can be taken back (`leave_back`). *It is tried first:* if a hearing were enough, somebody that did nothing might be heard and then made to serve (`hearing_alike`). What is left is an exception to being heard, for wrongdoers. A rule
mustn't say itself who they are, or it could name its critics (`sealed`), and on a doubt the exception reaches the innocent (`innocent_too`). With the wrong fixed beforehand and sure, it is consistent (`exception_stands`). So we don't claim that forfeiture contradicts itself. The two sides agree on whoever attacks and on whoever did nothing, and differ on whoever attacked and has stopped (`one_case`):
one says that everybody has to be left able to object, the other everybody but wrongdoers. For the first, an objection isn't worse for who makes it. Its price is that the quick go unstopped (`quick_unstopped`). What remains against them is a debt, a hold while the danger is open, and that others needn't deal with them but on their terms (#221).

**Old wrongs** (ledger #222, #223, #226). Most land was seized at some time. Do such wrongs lapse? Here they don't. A knowing owner's silence over a taking passes title only with the taking's help, so if a wrong settles nothing, also as part of what does, it passes none (`only_word`). A rule that counts such silence contradicts nothing else (`silence_rival`); it is this reading that excludes it. Silence lowers what is owed, by what a word would have saved
(`word_saves`), and time takes away proof (`stays_unshown`). Whoever takes a thing back has to be sure of not taking it from its owner. So a group may, exactly if the owner is surely in it (`who_may_reclaim`): of two that may own a thing, neither may alone and both may together (`one_of_two`). As less can be told fewer may (`time_narrows`), and nobody without a holder whose own it may be (`holder_too`). A holder with no part in the wrong
goes on meanwhile (`all_idle`). Read to the letter, the rule would close a murdered owner's land for ever, for nobody's sake. So once nobody is left whose it is, we take it to be open to all but whoever brought that about (`killer_only`). So the rule doesn't condemn the titles of today, nor call their origin right. Waldron (1992) has two arguments against such claims. One is that circumstances may make a wrongful holding rightful. That is no exception, as Waldron also says (25): with the taking left out the verdict is the same (`as_a_stranger`, #230). What it denies is that circumstances change no title, and that is the dispute over need (§1.1). The other is that a claim fades as its holder comes to live without the thing (18–19). There the taking does count, since it brought that about (`fading`, #232). Waldron's water hole is the best case for need we know: one source, enough for all, a drought nobody made. Most replies to need fail there (`only_one`). The verdicts part where the first users would have to draw less, though the others die of thirst, and there that the water stays the first users' rests on R31 alone (`drought_left`); need that comes by others' acts is met without it (`others_acts`). R31 has a ground for whoever grants that a loss lies on the one whose act brings it on another: a drought is nobody's act, and moving its loss to somebody else is one, so whoever moves it has to make it good (`must_repay`, #239). Need then gets at most a loan by force (`only_a_loan`). It doesn't reach a title that was never good in times of want. That rival stands once it has four additions (#240): without them two may have the same loaf (`both_may`) and an owner may be killed over its bread (`over_bread`). Even with them, one that wasted what it had starves beside the full store. Its price is that a people that surely was robbed gets nothing if it can't show its heirs. Nor does title say what may be done for a thing: read as
leave to use force, it clashes with every bound on force (`title_clash`), and with the bounds first one rule is left (`for_goods`).

Two recent critics land on the same places. Stayton (2025) argues a double bind: a weak universalisation
principle makes "justification is argumentative" plausible but doesn't yield unconditional norms, and a
strong one yields them but leaves that premise unsupported. The strong principle (every actor keeps its
ability to argue, in every context) is R1, which the model derives among all standards for goods (ledger
#32); the other premise is the bridge, which the model states and doesn't derive. Ashbach (2021) charges AE
with assuming property is all-or-nothing. The model's self-ownership is narrower than the one he attacks:
it excludes other robots and says nothing about how a robot uses its own body. So duties on one's own use,
as in a teleological ethic, are outside the model rather than refuted, while giving a body to God or the
community is refuted (ledger #2, #13). His temporal objection is answered for bodies given R1, and for goods
it needs openness (ledger #33). A right split by kind of use is beyond what the model can state (D3).
Older critics fit the same places. Frederick (2013) shows the conclusion is conditional on someone arguing
and covers participants rather than persons; both gaps are closed by R1's counterfactual clause, a named
premise. Brennan (2013) objects that proposing presupposes only liberties; a norm of liberties alone leaves
each body to anyone and fails the test (ledger #2). Young's (2015) controlling shares, overridable by a
coalition, give a body to others where the coalition acts, and are refuted for any shares (ledger #1).
Wollen's (2022) conjoined twins, who share one heart from the same moment, are outside the model: they
break its assumption that each robot argues with its own body (F1). Relaxed for one shared part, the test
agrees with Wollen if each twin presupposes exclusive use: no verdict meets both, and a priority is a
further premise. If each presupposes only use, joint use passes and the twin who would stop the heart is
refuted, and the criterion that decides copies picks this reading: twins who argue while sharing the heart
show that exclusive use is no condition of their arguing (ledger #60). Partial control, read as
separation logic's fractional shares (using the heart needs a positive share, stopping or altering it the
whole), gives the same verdicts: neither twin alone may stop it, both together may alter it as a joint act,
and an ordinary body is the case of the whole share (`AE.Shares`). The same holds for a twin who never
argues while sharing but could: its counterfactual dialogue needs a positive share at every round, and only
once it can never argue again may the other alter the heart alone (`AE.SharesTime`). A good two robots with separate bodies hold at once gives the same split (#59).

## 9. What is not shown

- **Fit.** Whether dialogues as modelled are argumentation. The model can only show that results don't
  depend on the details a critic targets. Which results depend on which robot-specific idealisation (resets,
  principals, a shared record, transparent proposals) is listed in justification.md §11; the core cites none
  of them.
- **Who may argue.** A body is somebody's if somebody who, for all others can tell, may argue one day never argues without it (#144, #145). One known never to argue isn't covered, a human no more than an
  animal (`never_good`); new means of arguing change that (`category_changes`). We state this as a cost. To end the ability to argue for good is to kill, the killer gets nothing by it, directly or through a
  friend (`barred_no_gain`, `follow_only`, #148, #152), and an irreversible act nobody declared beforehand is presumed meant until shown otherwise (`fixed_holds_cleared`, #149). Whoever acts against another has to be sure, in every way things may be for all others can tell, unless the other made the doubt by its
  own wrong (`one_standard`, #156). No degree short of that will do: where one of a group is innocent and nobody can tell which, each may pass it (`degree_fails`).
- **Readings.** Prevention, duress, the letting-go readings, fresh start and openness are readings of the presupposition, stated as
  premises (premises.md), and so are publicity's yielding only to security (R27) and least sufficient force (R28), the latter adopted, not
  derived; so too that an act doesn't shield what must be taken to stop it (R29), that a rule has no idle prohibition (R30) and that it looks at acts and not at circumstances (R31). Enforceability and the exemption follow from R26 and the test only where force can be measured to the act (F10); where it
  can't, defence rests on enforceability again, and on R28 for what force may take beyond the act (#94–#105). The model shows what follows
  from each, not which is the concept of arguing.
- **Verdicts many will find wrong.** An intuition about a case tells against the premises that give its verdict, taken together (`tells_against`, #165), and we hold those that help us and those that don't to one standard (criticisms.md §9). By it five verdicts count against the
  model: that a conscious human who surely will never argue may be owned (silence doesn't show that it never will: whoever looks like someone found to argue is protected, `precedent_only`, #168), that a castaway has no claim to a place (it may use an empty one, until the owner needs it), that somebody may starve beside a full store, that a death, and pain nothing would have relieved, are owed nothing, and that a guardian may kill those who would save themselves by killing a blameless danger.
- **Where we chose.** Four rivals have been put side by side with the model at the same standard, and in none of the four is either side refuted (#240–#245).
  *Acting for arguing:* whoever acts is nobody's good, whether or not it will ever argue. It parts from ours only over one that surely never will (`part_only_never`). As stated a wolf may never be killed (`wolf`) and no animal used, since none can give leave (`no_leave_no_use`); mended, it has a second class of protected beings. Ours lets a conscious human who surely never will argue be owned.
  *Title that yields in want:* it takes nothing from an owner, so it has no loss to make good. It needs an order among those in want (`both_may`, `one_may`), a rule for which owner is asked, need without fault, and that no owner is killed over bread (`over_bread`); and what an owner may do ends though nobody did anything (`without_an_act`). Ours lets somebody starve beside a full store, and so does the rival if that one wasted what it had.
  *One room kept open:* it costs one room and refuses one taking (`one_left`, `refused_once`), and gives a castaway a voice and not a living. Ours leaves it without a place of its own, and lets it use one that stands empty. R38 agrees with both (`fits_both`), if what others do is told by what one is using.
  *Claims that count while pressed:* section 3. Ours keeps a thing for one that is silent and may no longer want it.
  *Whoever denies the model* is bound by it, and isn't anybody's ward for being wrong: if objectors were, no objection would count, and a wrong model would look like a right one (`none_counts`, #258).
  *Side by side.* Undecided rivals may live apart, and whoever asks to be let alone with its norm in a domain of its own grants the like to all that ask (`asks_grants`, #252). That gives domains shut to each other without need of R31, to a commune as to an owner. It doesn't say which (`any_division`), though a domain that others' coming or grabbing changes isn't one where one is let alone. That rules out standing equal shares and bare possession, and leaves title (`kept`, #255), from one of several starts, of which only first use names no day, and each of the others has to use it until its count is done (`no_day`, #260). One robot may be such a domain by itself, since any larger least size lets one member's leaving end the others' (`least_is_one`, #256). And it doesn't reach whoever claims its norm over all. Nor does it follow from their being undecided: a border held against one that grants none is a norm forced too (`borders_too`).
  The model takes arguing, title, no room kept and claims that last, and these are its author's choices.
- **Doubt about the norm.** The model says which doubts about facts protect somebody, and its own premises are chosen and not proved. Guerrero (2007) holds that whoever knows that it doesn't know whether a living thing counts is to blame for killing it, unless something of moral weight compels it. That speaks to whoever holds the model, and we have no answer that makes it idle: it is a reason for one's own conduct, over animals and over a full store alike.
  It isn't leave to force others. If doubt were enough to stop an act, some norm that may be right would forbid the stopping, and each could stop the other (`each_may_stop`, #244). So force goes by a norm that is claimed and answered for (`one_claim`). This is a reading, and it leaves whoever is spared by nobody's conscience with nothing.
- **Which contradiction.** "Performative contradiction" has five readings here (justification.md §9):
  the model's (a rule forbids some proposer's means), the logical one (it can't be justified together with
  publicity), advocacy, the actual speaker's ("self") and all proposers' at once ("every"). The model's
  coincides with the logical one when a proposal uses exactly its proposer's means (`some_iff_logical`), and
  advocacy is weaker, so every result holds under all three. Under "self" a refutation holds when the robot
  its witness names is the one arguing, which keeps every result in a debate where the one wronged can speak,
  and loses the results against privilege when only the privileged speak (`privileged_split`). Under
  "every" only rules forbidding all proposers' means are refuted, such as slavery for all
  (`forbid_all_refuted_every_way`).
  The distance between "self" and the model's reading is impartiality and generality: if a rule treats whoever is in a place alike, and is argued for as holding in every history, then whatever fails anyone is contradicted by each speaker's own argument
  in some history (`own_iff`, `two_steps`, #161). A privilege by name, or a verdict for the present only, escapes the speaker's contradiction (`named`, `stronger_now`) and is refuted by equal standing alone.
  A critic who reads the contradiction as the speaker's alone should say
  which results that reading drops; premises.md lists them result by result.
- **How near it is to a priori.** a-priori.md sorts every premise by who can refuse it. Whoever claims that any norm is right for all has granted what gives each its body. For goods more is needed, each piece of which can be refused without contradiction. So the model isn't a priori as it stands: nearly for bodies, and for goods under named conditions.
- **The argument from openness** (§1.1). Its premises are R13, R23, R35 and R37, with the standard of proof (#156). None is proved, and §1.1 says who may refuse each. It can also be started from what it is to justify a rule *to somebody* (#191, #192): to answer whatever that one can object. A rule that silences somebody can't be justified to its victim (`someone_left`), but may be to those it favours (`favoured`), unless an objection
  counts for what it says and not for who raises it (`justified_to_nobody`). Korsgaard's argument that reasons are public, as meanings are (1992: 94–99), suggests that premise and doesn't prove it: that a reason can be told to everyone doesn't make it count for everyone, and an egoist who owes an answer only to what silences itself is consistent (`only_told`), as Geuss and Nagel object (in Korsgaard 1996: 198, 208). For whoever claims a rule
  to be right it isn't needed. What never argues is silenced by no rule, so speaking for others doesn't widen who is covered (`nothing_to_silence`). Being heard protects no single thing one could argue from, since whoever is put out of one room can object from another (`from_elsewhere`): that takes the count by acts (R17) or step 5.
- **The test, fresh start and openness.** Answerability and its persistence are derived, given the test as
  formalised (§3.6–3.7, ledger #32–33). What they rest on isn't: the self-application test, fresh start and
  openness. The test is one of a family, indexed by whose means a proposal must leave permitted; its
  refutations hold under every larger set and its uniqueness results belong to the largest
  (`refutation_monotone`, `smaller_passes_more`). (The bridge, that a justified rule passes the
  test, is a separate premise: §9 and justification.md §9.) Openness fixes the proposer's horizon at
  "until it lets go". So a critic of persistence now has to reject openness, which argumentation ethics
  shares with discourse ethics (Apel, Habermas).
- **Built-in notions.** Possession is a function of history with taking up and letting go built in (fixed by
  three principles of control, each needed: `title_unique`; the first, homesteading, is what the test demands of a holder's dialogue, given that a dialogue stands on what its robot holds, F3 for goods arguing needs and R11 or R10 for the rest);
  the characterisation holds over labelled events (keep, take up, release, deliver, seize) for any number of
  goods (`characteriseS_labelled`), and the engines' own title function agrees with it on every short
  sequence (`rust_and_lean_agree_on_transfers`). The
  theorem is that the counted dialogues track it and the rivals track other functions or none. A norm
  gives each resource one verdict per history, so a right split by kind of use can't be stated (Ashbach's
  bundles). The core assumes one holder at a time (F4); a good two robots hold at once is checked
  separately (#59), and for an organ that is part of two arguers' bodies (Wollen's twins) the criterion
  that decides copies picks the use reading, under which stopping it is refuted (#60).
- **Bounds.** The extensions (sections 4–6) are checked exhaustively at two to four rounds, two or three
  robots, one or two goods; the core is proved at every length, and so are necessity, copies, resets,
  forced sale, who may stop an aggression, and grading by consequences. The engine's studies are bounded
  too: three units over three rounds, and two to four units with one or two goods each for dominance.
  Two colluding aggressors are measured only at two units and two rounds: there, two false
  testimonies defeat a rule requiring two, and three are needed; revising findings undoes less than
  against one aggressor (kernel.md §9.6). The evidence model alone reaches three units over four rounds.
- **The exemption's duration.** Whether an aggressor's exemption ends with its act (R7), lasts for its goods
  up to the damage (R7″), lasts until it settles (R7‴) or lasts (R7′): the test alone passes all. The kernel holds whoever attacked a life until the victim or its heir pardons it, or it is seen to be no danger any more. That took R7‴ (#128, #131); it follows without it, as defence while it is open whether the attack is over, and only for a life, since a hold the held can't end takes its body for good (`hold_only`, `only_for_a_life`, #169). Given F10, late force and late restraint
  on a body fail (#94); between R7 and R7″, compensation in goods, F10 says nothing. Compensation for a destroyed good separates R7
  from the other two; estoppel's standing depends on R7′. The results that turn on it are force and
  compensation after the act; self-ownership, possession, the characterisation and the refutation of
  excess force hold under every reading. premises.md ("The exemption's duration, result by result") lists
  each result's verdict under each reading, and a test keeps that list complete.
- **Positive duties.** A duty owed to somebody and not enforced is refuted only where to perform it crowds out its bearer's arguing (`crowding_out_refuted`), and is otherwise left open (`compatible_duty_passes`). What may be enforced is another matter (§1.1, step 5).
- **Metaethics.** The model makes no one argue, and derives no "ought" from facts. Read as a constraint on which norms are admissible, the test plays the part that "ought implies can" plays for the
  unless clause of Russell's (2022) barrier to deriving normative conclusions from descriptive ones; Lean checks a two-field analogue of that barrier, not her theorem. What it settles is which
  norms can be proposed without contradicting what proposing them presupposes, and every defence of coercion
  is such a proposal, whoever makes it. The silent coercer, who proposes nothing, is not thereby outside the
  norms. Its act is an aggression because of its victim's dialogue, which counts even where force
  prevented it (R1), and the norms permit stopping it (section 4). Why anyone should argue at all remains
  outside the model (Baginski, `papers/strategic-rational-agency.md`). Avalos (2026) argues that no
  performative contradiction can refute a norm, because no norm is a precondition of an act. The model
  agrees: what a witness history refutes is a descriptive claim about a rule, that it guarantees its
  proposer what proposing it uses. Rejecting the rule takes the test as a premise, a step stated and proved in that form (Lean
  `AE.Form.refuted`, `bridge_needed`; justification.md §9). That premise follows from publicity, itself normative, that a
  justified rule permits its own advocacy by everyone it applies to, given that proposing uses the
  proposer's means and that a rule permitting an act permits what the act needs (`bridge_of_publicity`).
  Neither of these two steps is idle: without either, publicity holds and the test still fails
  (`use_needed`, `closure_needed`). Read as logical inconsistency, refutation is the same relation, given
  that a proposal uses exactly its proposer's means (`some_iff_logical`); read as the actual arguer's only,
  it keeps the refutation of slavery for all and loses the results against privilege (`privileged_split`).
  Publicity in turn is two readings, each needed:
  argumentative justification (some proposal of a justified rule is permitted) and universality (it
  permits every proposal if it permits one) (`publicity_iff`). The refutations need less than either: only
  that a justified rule permits each proposer's means (`means_refutes`), which permitting every proposal
  gives but does not follow from (`means_not_advocacy`). The model claims no
  undeniability, so his case from private judgment doesn't reach it, and it uses no purpose of arguing.
  His reductio, that a permission to stop arguing would make nonaggression temporary, is answered by a
  result: protection outlasts the dialogue (§3.6–3.7, ledger #32–33) (literature.md, AV1–AV13).

## 10. Conclusion

Argumentation ethics, made exact, is neither refuted nor proved wholesale. That a claim is open to criticism gives each its
body, for whoever claims a rule to be right, and with R37 puts the burden on whoever forbids; which answer meets it, and so property, is a
premise with named rivals (§1.1). By the second argument its core, self-ownership and
first possession of what arguing uses, follows from one standard of rational criticism, the only one of
the seven tried that survives its own test (and, for a good, the verdict of every standard that does and
starts afresh), and the facts of arguing, given that the test
leaves the proposer its means alone (R2, §3.6, which rests on security, R19). Its persistence
over time follows from openness. A justified rule may deprive nobody of the place it argues from, and title sees to that;
it provides no place to one that has none. Its extension to all goods rests on a premise
its critics were right to point at, which an economy of fiduciary robots supplies. A second route to title rests on publicity yielding only to
security (R27) and on any good's serving in arguing (F9), or on a rule's having no idle prohibition (R30). It gives title to the uses one makes, and to a whole thing only where they fill it. Defence in proportion, and only while the act lasts, follows where force can be
measured to the act (F10) and an act doesn't shield what must be taken to stop it (R29); elsewhere it rests on enforceability and a reading we adopt (R28). Where libertarian
theorists disagree among themselves, on force after the act, compensation, who may defend, title transfer, forced
sale, limited liability and arbitration, the model takes sides, with witnesses. Where the test can't take
sides (credit, fraud, acceptance of gifts, labour and abandonment, whether a lasting exemption is against
anyone, whether consequences grade an aggression, whether partners answer for each other), it says so, and the choice is a convention. Each
result is a fact about a rule, and the step to what is justified is one premise, stated as such. In the
engine the same order deters only through the certainty of detection, since severity beyond return is
not common ground. Every result is tied to its premises in a ledger, so a critic knows exactly where to aim.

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

- Fuenmayor, D., and Benzmüller, C. (2018). "Formalisation and Evaluation of Alan Gewirth's Proof for the
  Principle of Generic Consistency in Isabelle/HOL." *Archive of Formal Proofs*, `GewirthPGCProof`. (read)
- Gewirth, A. (1978). *Reason and Morality.* Chicago: University of Chicago Press. (read in part)
- Gewirth, A. (1979). "The Basis and Content of Human Rights." *Georgia Law Review* 13: 1143–70. (read)
- Nozick, R. (1974). *Anarchy, State, and Utopia.* New York: Basic Books. (read in part)
- Regis, E., Jr. (ed.) (1984). *Gewirth's Ethical Rationalism: Critical Essays with a Reply by Alan Gewirth.*
  University of Chicago Press. (read)
- Guerrero, A. A. (2007). "Don't Know, Don't Kill: Moral Ignorance, Culpability, and Caution." *Philosophical Studies*
  136: 59–97. (read in part)
- Graf, K. (2011). "Action-Based Jurisprudence: Praxeological Legal Theory in Relation to Economic Theory,
  Ethics, and Legal Practice." *Libertarian Papers* 3, 19. (read)
- Dominiak, Ł. (2023). "Argumentation Ethics, Self-Ownership, and Hohfeldian Analysis of Rights." *Journal
  of Libertarian Studies* 27(1): 19–37. (read)
- Dominiak, Ł., Wysocki, I., and Wójtowicz, S. (2023). "Dialogical Estoppel, Erga Omnes Rights, and the
  Libertarian Theory of Punishment and Self-Defense." *Journal of Libertarian Studies* 27(1): 38–61. (read)
- Frederick, D. (2013). "Hoppe's Derivation of Self-Ownership from Argumentation: Analysis and Critique."
  *Reason Papers* 35(1): 92–106.
- Brennan, J. (2013). "Hoppe's Argumentation Ethics Argument Refuted in Under 60 Seconds." *Bleeding Heart
  Libertarians*, 12 December.
- Young, A. T. (2015). "Argumentation Ethics and the Question of Self-Ownership." *Journal of Private
  Enterprise* 30(3): 79–88; van Dun, F. (2015). "Reply to Andrew Young." Ibid., 89–102.
- Block, W. (2011). "Rejoinder to Murphy and Callahan on Hoppe's Argumentation Ethics." *Journal of
  Libertarian Studies* 22: 631–39.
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
- Nagin, D. S. (2013). "Deterrence in the Twenty-First Century." *Crime and Justice* 42(1): 199–263. (via
  NIJ 2016)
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
- Kinsella, N. S. (1996a). "New Rationalist Directions in Libertarian Rights Theory." *Journal of
  Libertarian Studies* 12(2): 313–26.
- Kinsella, N. S. (2003). "A Libertarian Theory of Contract: Title Transfer, Binding Promises, and
  Inalienability." *Journal of Libertarian Studies* 17(2): 11–37.
- Murphy, R. P., and Callahan, G. (2006). "Hans-Hermann Hoppe's Argumentation Ethic: A Critique." *Journal
  of Libertarian Studies* 20(2): 53–64. (read)
- Nine, C. (2008). "Superseding Historic Injustice and Territorial Rights." *Critical Review of International
  Social and Political Philosophy* 11(1): 79–87. (read)
- Rothbard, M. N. (1982). *The Ethics of Liberty.* Humanities Press.
