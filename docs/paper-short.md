# Which Rules Can Answer for Themselves? Argumentation Ethics, Machine-Checked

*Short version, for submission. The full draft is paper.md; it leads with the self-application test (section 6 here) and gives the details left out. Every formal result here is
proved in `lean/Justify.lean` or checked by the code in this repository, and premises.md maps each result to what it rests on. Readings of the literature, and which premise a
published claim targets, are the project's editing (literature.md), not checked results. Names in code type are Lean theorems; codes such as R31 name premises in the ledger, where P1 is R33, on the ground of R13, P2 is R37, and P3 and P4 are R35 and R36.*

## Abstract

Hoppe's argumentation ethics holds that whoever argues presupposes self-ownership and the property of first users, so that a norm denying them is refuted by the act of proposing it. The
debate has stalled on what such a contradiction is, whose it is, and whether it reaches beyond the body. We start instead from what it is to claim that a rule is right: to leave the claim open to whatever anyone
may object. In a model of robots, bodies and goods, two questions do most of the work. *Can everyone still object?* A rule that lets somebody be silenced may keep the objection to itself from being put,
and can't be claimed to be right by anybody, those it favours included; so each body is its robot's, and an attacker, who can be heard by
stopping, may be resisted until it does. *Why may I not do this?* If the answer that counts is that a use rightly begun would be stopped, first possession is the only rule for
goods, and nobody may be seized for keeping its own or for refusing to serve. That title outlasts the act of using takes one more reading: that a pause doesn't end a
use, or that whoever tells a speaker to finish elsewhere has to be sure that elsewhere will do. A second argument supports the first from another side: among all standards for which dialogues count, those that leave their own proposer what proposing uses, and
start afresh when their dialogues lapse, give first possession and nothing else. The central results are proved in Lean, for any number of robots and, where histories matter, every
length. We name each premise and the rival that is left if it goes: an egoist who claims only that a rule suits it, need, ownership in common and a claim that ends with the act are consistent, and nothing here refutes them.

## 1. The problem and the method

Argumentation ethics (Hoppe 1988, 1989) grounds libertarian rights in the presuppositions of argument: a norm that contradicts what arguing presupposes can't be consistently proposed.
Its critics press four kinds of objection. The presupposition isn't what Hoppe says (Murphy and Callahan 2006: non-interference is presupposed only during the argument). The
inference fails, since a performative contradiction isn't a logical one. The norm language leaves out rivals. The argument doesn't reach beyond the body.

Each side reads the key terms its own way. We fix them in a model small enough to enumerate and general enough to prove things about, and ask what each objection denies.

One thing had to change on the way. That a master who argues for slavery contradicts himself isn't so: he does nothing his rule forbids. What fails is the rule, before the slave. An
argument from presuppositions therefore needs a step from the slave's case to the master's, and most of this paper is about that step and what follows from it.

"A priori" here means: true in every model of the premises. The premises include facts, so the results are conditionals, and the repository's ledger lists what each rests on.

**Who it is about.** The agents are robots, which differ from humans where objections bite: they can be copied, reset, paused and operated. Everything in the world is one of three (`only_three`). A *robot* can argue, awake or asleep: an adult. A *drone* can't yet: a child, or one that may regain the faculty. A guardian decides for it, and may not risk a lasting loss to it for nothing (`idle_harm`). A *good* surely never will. Unless a drone is named, what follows is about robots and goods.

## 2. Whom a rule has to answer

Whoever says that a rule is *right*, and not only that it suits it, makes a claim, and a claim is open to criticism. That much discourse ethics shares. What does it take to be open? Not that every criticism is met, nor that
somebody may criticise, but that whoever may have one can put it:

> (P1) a claim that a rule is right is open only if the rule itself keeps nobody who may have an objection from putting it, now, whatever others may lawfully do.

The reason is that a claim that something is so relies on its errors coming to light, and a rule that lets objectors be silenced takes away the means. It is the rule that has to be tested, and it is the rule that shuts the critic up. Can't
somebody else say it? Only where one that is heard surely has every objection that the others have (`one_for_all`). Others can't rule out that somebody has one of its own: what was done to it, what it saw, whether it agrees. Then all objections come out,
whatever they are, exactly if everyone is heard (`everyone_needed`).

This takes the step from the slave's case to the master's. The slave may not object. So the master, who may, still can't claim that the rule is right, since for all it can tell the objection that would show it wrong is the one its rule
suppresses. This is close to Forst's right to justification (2020), in which whoever a norm bears on has a qualified veto; but we use only one objection, that somebody can't object, and need no theory of which reasons are good.

P1 is a premise, and may be refused in three ways. *"I answer whatever reaches me"*, says a critic, and that is openness enough. It is consistent. But then any claim is open whose maker silences everybody (`anything_ready`), and such a critic can't say that nothing stands against its rule: that all it heard is answered shows this exactly if everyone is heard (`sure_iff_heard`). *"I say only that the rule suits me."* Then nobody else need be
heard (`suits_me`), and nothing has been claimed for the rule. This is close to the egoist that Geuss and Nagel put to Korsgaard (1996: 198, 208). To leave it out too takes a premise more, that an objection counts for what it says and not for who raises it (`justified_to_nobody`), as Korsgaard's argument that reasons are public suggests (1992: 94–99). *"The proof of an error may lie in anything."* Then no act that uses anything up would be permitted
(`too_wide`), objecting included; so P1 speaks of what somebody has to say, and not of all that might be evidence.

Whoever uses a rule and claims nothing for it contradicts nothing (`still_used`); it only has no justification to offer. And that arguing can't be argued away (`no_standing_reason`) gives nobody a duty to argue.

Whoever argues against all this is bound by it, and is nobody's ward for being wrong: if objectors were, no objection would count, and a wrong model would look like a right one (`none_counts`).

Whoever others can't rule out will argue is covered, asleep, ill or still growing. One known never to argue isn't, a human no more than an animal: its body is a good, which others may own or protect by agreement (`never_good`). That is a cost of the approach. (Kinsella, 2006, also rests the right in one's body on rational agency and direct control; the article doesn't take up this case.) The rival line, that whoever *acts* is nobody's good, contradicts nothing. As stated it shields a wolf that attacks a child (`wolf`), and mended it needs a second class of protected beings. Whoever doubts which line is right has a reason to spare such a being (Guerrero 2007), and we have none to give against it. But a doubt gives no leave to force others, or each could stop the other (`each_may_stop`): force goes by a norm that one claims and answers for.

## 3. The body: can everyone still object?

The body is in every way of objecting there is. So under P1 each body is its robot's alone (`body_from_openness`), with one amendment that we come to.

Two clauses of P1 matter here. Without "whatever others may lawfully do" one is heard by luck: the master happens to let the slave speak (`by_luck`). And "now" is meant. If it were enough that everybody is heard some day, a body might be taken for a while (`some_day`, `not_later`). But the claim is made, and acted on, now (`whenever`), and until an objection is heard the act goes on alike whether it is good or not (`same_either_way`). What can be made good may wait for its hearing. To be used against one's will is a loss nothing undoes, so there the hearing has to come first (`before_use`). A critic has to say that a time of service can be paid for like the hire of a thing.
This is where Murphy and Callahan's reading parts from ours: a rule that gives somebody its body only while it is arguing lets it be seized before it speaks, and then it isn't heard.

*Whoever takes, and claims nothing,* isn't reached by P1. It is by what binding is. Not knowing the law is no excuse, but only for whoever could have known it. So let a norm bind only whom it leaves able to find it out and to check it, whatever others may lawfully do. Then any norm that binds everybody leaves each its body, whichever norm is right (`binds_all`). A critic can say that a norm binds only some. Then the others are under none, and a slave does no wrong by running (`outlaw`). What others do takes from one's being able, as we read it, only if it takes what one is *using* (`kept_out`). Told by what one needs, no norm could bind two where there is one seat (`one_seat`).

*A second kidney.* One could object without it. But whoever takes it has to use the body it is in, so nobody may take any part, needed or not (`no_part_alone`).

*One asleep* has no way to object now. That its body is still its own takes a premise besides, that a verdict doesn't turn on who is arguing at the moment (R23). Nor does this bar others from helping it: of one that can't object now we ask whether it loses something lasting by what is done, or has refused it.

*An attacker.* Taken without exception, P1 would shield an attacker's body too, and forbid all defence (`defence_clash`). This is an old objection to argumentation ethics, and it is right about the unqualified claim. But an attacker can be
heard: by stopping. What has to be left to somebody is some lawful conduct of its own, *from now on*, under which it is heard; so P1 is to be read, and as yielding where every rule leaves somebody without. Force that ends when the attack does leaves that (`defence_open`).
Force that goes on whatever its target does leaves nothing (`late_unheard`). "From now on" matters: counted from the start, whoever once did wrong might be used for ever (`from_the_start`). So the same
question gives the limit of defence in time. What it doesn't say is which conduct may be asked for; section 4 takes that up.

*Things.* Whoever is put out of one room can object from another (`from_elsewhere`). So the need to be heard gives no title to things. The critics are right that this part of the argument stops at the body.

## 4. Goods: why may I not do this?

Being heard isn't enough here. A rule may let everyone speak and be moved by nothing: "you have been heard, and it stays forbidden" (`heard_unmoved`). Suppose therefore

> (P2) what a rule says of an act turns only on what tells against the act, and on whether one could object by it.

This is impartiality asked of acts: the same grounds, the same verdict. By itself it lets a rule forbid everything (`all_shut`). With P1 it doesn't. If something one could argue by were forbidden though nothing tells against it, then so would be all that is like it,
and with that every way to object that is left. So **every prohibition needs an answer** (`answers_follow`), and the burden is on whoever forbids, with no presumption of liberty supposed. A critic may let something tell *for* an act as well, that it is the only way left to object, and
permit just that (`only_that`). That is consistent, and gives everybody a place to speak from and nothing more. Our reply is that whoever uses a thing claims nothing by it, and whoever forbids it does.

A rule that has an answer for each of its prohibitions, and respects every answer that counts, is exactly one that forbids nothing idly (`answered_iff_tight`), and which answers count settles which rule it
is (`grounds_fix`). So the dispute over property is a dispute over answers.

One answer drops out. "Your use keeps me from it" is true of everybody's use of whatever one at a time can use, and tells against whoever gives it as much as against anyone. If it counts, the thing is shut to all
(`shut_out`). A mere wish is no answer. Suppose instead

> (P3) the answer that counts is: *you would stop a use that was begun when nothing told against it, and wasn't let go.*

Take every use by another to stop the first, as where one at a time can use a thing. Then first possession is the only rule: what nobody has used is open to all, and its first user has it (`title_only`). A taking changes nothing, because something told against the taker's use when it began. Were any
use that is going on to count, a taking would turn the answers round, and force would answer an objection (`force_answers`). Where another's use stops nothing, because the user is away and it gives way on return, nothing tells against it (`meanwhile_open`).

Nor does openness choose P3. It sets a floor. Need, if it says of a body what it says of bread, silences whoever's body another needs more (`need_silences`); but title would silence a castaway where others have every place (`title_silences`). Both have to stop there, and above that floor any answer passes (`floor`), "you have one to spare" among them (`spare_leaves`).

P3 is close to its conclusion, and we don't call this a derivation of property from nothing. What a claimant has granted so far speaks of bodies, and can't tell two rules on goods apart (`silent_on_goods`). But whoever asks to be let alone with what it has, no act of another's changing whose it is, has asked for first possession and no other rule (`let_alone_title`). One point is left even then, which provisos since Locke are about (Nozick 1974: 178; Otsuka 2003: 24): whether what nobody has used is kept for whoever is in need. Nozick puts it so that it speaks of an act, "you leave me worse off than if you had never come", and a rule that looks at what was done needn't refuse that. But it settles nothing. Where there isn't enough for the uses of both, the owner can say the same of the stranger (`each_other`), and where there is enough, first use shuts nobody out (`open_anyway`). What can still be said is that one loss is the graver. Even then a rule that settles every case has to come back to who had the thing, at the latest where both stand to lose alike (`says_nothing`): need can be put before first use, and not in its place. To put it there is to draw a line between losses, and to say why it lies where it does; title is the rule without a line, and the only one but its opposite by which nobody's leave ends without an act (`first_or_newcomer`, `ends_by_nobody`). And once somebody has rightly begun, need can't end its use at all, if whoever begins to argue from a thing is to be let finish and the verdict doesn't turn on who argues (`lasts`, `no_matter_what`). So need has a place at most where a thing is still nobody's (`need_first_meets`).

P3 can also be traded for four conditions that speak of neither answers nor first users: what nobody has used is open; a permitted use makes a thing its user's alone; whoever may use it and lets go leaves it open; and a forbidden act changes nothing. They leave exactly the same rule (`four_conditions`). So whoever denies P3 denies one of these. Three contradict nothing here.
- *Need:* "you keep it from one who needs it more" tells one user from another too. But need can't simply be added to P3. Then P3 tells against the needy one and need against the user, and nobody may use the thing (`both_shut`). It has to override, and if each needs what another has, everybody may then take from everybody (`always_yields`). What stands is need against somebody who can do without. (Among those who grant it, it may be lived by in any case. Whoever asks to be let alone with its own norm grants that to all who ask, `asks_grants`, a single robot as well as a commune, `least_is_one`.) Such a rule is steady (`steady`), but it drains whoever saves (`drained`), can't be sure of a surplus unless what one may yet need has a bound (`no_bound`), and mostly has no answer to "why me, and not another who can spare it?" (`why_me`). Made to last, it is a cap on what anyone may use (`bound_iff`), which falls as others come (`arrival_lowers`), or title from an equal start, which leaves whoever comes a day later with nothing (`by_arrival`), and until everyone surely is counted can't begin, so that uses once begun go on meanwhile (`no_day`). None of this refutes it. And where one water hole is left, with enough for all, in a drought nobody made (Waldron 1992: 24), most of these costs don't arise. The rules then part where the first users would have to draw less, though the others die of thirst. That a norm decides every case and treats all alike shows neither need nor title (`proves_neither`). Only a premise that a rule looks at what robots have done, and not at what they lack (R31), leaves need out. It has a ground for whoever grants that a loss lies on the one whose act brings it on another. Hunger may be nobody's act, but moving its loss is somebody's, who then has to make it good (`must_repay`). A title that yields in want from the start moves no loss. It stands too, once it says which of two starving takes the one loaf, and that no owner may be killed over it (`both_may`, `over_bread`); and whoever wasted what it had starves under it all the same.
- *All in common:* "not everyone has agreed" shuts what nobody has used to everybody. Without exception it shuts the places people would agree from, and P1 excludes it (`unagreed_silences`). With those left free, what excludes it is that nobody's use would be stopped, which is again a premise (R27).
- *Tenure by the act:* a claim ends when the act of using does. Read "let go" so, and the same theorem gives a title that lasts as long as the act.

**Title that lasts.** The third is the serious one, and it can be narrowed. Whoever ends another's claim has to be sure that the use is over (`one_standard`), and short of its user's word whatever is seen might be a
pause. So a sign that never calls a use over too soon shows only with that word (`only_word`), and that is title; any other sign would, in some case, cut off somebody who wasn't finished (`some_cut`). Nor need a thing lie idle: with use meanwhile, the rival permits more only when both
want the thing at once (`only_on_return`). What this supposes is

> (P4) a pause doesn't end a use.

A critic may say that whoever comes back begins a new use. But then the other's first reply ends the use an argument is made from (`reply_ends`), and if replies are let pass, and other uses are treated as arguing is, no pause ends any (`from_replies`). What the critic has left is one answer: *finish it elsewhere.*

**"Elsewhere."** Nobody can say that of a body (`no_elsewhere`), so Hoppe's step from bodies to all scarce goods (1989: 160) isn't immediate. Said of things every time, it lets nobody finish (`never_said`). So it must stop after some number of moves (`must_stop`), and why that many has no answer in arguing. And whether elsewhere will do, others can't tell. If whoever moves a speaker has to be sure of it, it may do so only by the speaker's word (`by_its_word`). Then what one has in its own right, and has once said is its own, stays so until it lets go (`let_me_have`); a borrower can't keep a loan by talking on (`by_leave_yields`). A newcomer that says "let me *begin* here" doesn't have the same claim: if beginning went before finishing, nobody would finish. This gives what whoever argues asks for, to be let finish, for every thing one has spoken for. It doesn't decide against need. Lasting title rests on this, on P4 with the standard of proof, or on one of the grounds of section 6.

**Pay or be seized.** One gap is left by section 3. If it is enough to have some conduct that ends the force, a tribute is in order: whoever is seized unless it pays can end it by paying (`tribute_open`). It needn't forbid anything: "keep it, by all means, and then I may seize you". So P2 has to be read of what may be done to somebody in an act as well as of whether the act is forbidden. To go about one's business is itself a use, and seizing would
stop it. Then somebody may be stopped in exactly the conduct that some answer tells against (`stopped_iff`). With P3, an attacker may be. Whoever keeps its own, stands by or won't serve may not (`no_tribute`). Nor has such a one agreed by living here or by being rational: where it is bound whatever it says, it isn't its word that binds it (`no_way_out`). So there is no forced labour, no tax on what is one's own, and no enforceable duty to rescue.

This stands and falls with P3. Let need override it, and tribute to need is back, in goods and in labour alike (`need_returns`). There is a bound even then: a need that nothing one does would meet leaves whoever it tells against no way to be
heard (`insatiable`). So whoever takes need for an answer must bound it, or give up self-ownership too.

**How much one use takes.** Many things hold several users. If a rule refuses what would stop a standing use, and nothing else, title is to uses: a robot owns the whole of a thing exactly when any use by another would stop one of its
own (`whole_iff`). Whoever has worked all of it meets that (`work_fills`); whoever uses a corner owns the corner (`corner`). This is less than ownership of land is often taken to mean.

**A place to stand.** Lasting title in every place might leave a newcomer none. But whoever comes was somewhere, and whoever is made has a place from its maker (`maker_supplies`). Nobody may be deprived of a place to argue that it has and doesn't part with (R18), which title already gives (`place_kept`). *The price:*
one whose place is destroyed by nobody has no claim to another (`ruined`), since nobody owes anything over what it had no part in (`disaster`). To keep one room open to all would give it a voice, for the price of one room (`one_left`). That is the mildest rival we know, and a community has good reason to agree on it. It isn't shut out of everything, though: it may use a room that stands empty, until the owner needs it, and may then be put out only if it surely is no worse off than if it had never come in (`mended`). Whoever is there by the owner's own act, or by nobody's, isn't put out where it can't live (`put_out_only`).

**Land that was stolen once.** Most land was seized at some time, and a title that never lapses may seem to condemn whoever holds it now. A forbidden act changes nothing, and with the taking left out not even a knowing owner's silence passes title, only its own word (`only_word`). But whoever takes a thing back must be sure that it takes it from nobody whose it is. So those may who together surely include the owner (`who_may_reclaim`), and as evidence fades fewer may (`time_narrows`).
A holder that had no part in the wrong goes on until a claim is shown, or nobody could use anything old (`all_idle`). *The price:* a people that surely was robbed gets nothing if it can't show who its heirs are.

## 5. When force may be used

Sections 3 and 4 say whom force may be used against and when it has to end. How much is a further question.

**How much.** Nobody may be deprived of what it argues from (R18), unless every choice would deprive somebody (R20). So killing answers only a wrong that would itself deprive someone of arguing, and never one against goods (`lethal_ceiling`). Compared kind by kind, force may
take no kind of loss that counts and that the wrong wouldn't cause (`proportion`); we count what no goods can make up for, so a thief may be held and not maimed. What force takes is told without the forbidden act: somebody that starves may be kept from another's bread, since that puts it back where it would have been (`put_back`), and may not be shot for it (`shot`). To count what it would have with the wrong done gives a wrongdoer what asking couldn't (`got_by_wrong`). The price is that somebody may starve beside a full store, and its owner has wronged nobody. Within that, something milder rules out what is stronger if it does as well in every way things may be, for the defender too (`sure_rules_out`).

**An argument carried on during an attack** isn't protected as a use of its own. That follows from a premise title needs as well, that a forbidden act changes no permitted use (R21): the attacker can keep its arguing by stopping, and its victim has no such way (`attack_unshielded`).

**Doubt.** Whoever acts against another has to be sure, unless the other made the doubt by its own wrong (`one_standard`), and no degree short of sure will do (`degree_fails`). So whoever attacked a life may be held while it is open whether the attack is over or only paused, and no longer (`hold_only`, `shown_ends`). If it attacks again, the terms it was let go on don't serve a second time (`once_each`); what holding costs may decide between ways that are as safe, and never whether to let it go (`always_freed`).
Where nothing would show that it has stopped, P1 yields, and the doubt is its own making (`somebody_left`). One may strike first only at one that is armed, was asked, didn't stand down and can't be stopped by less (`stand_down_only`), except where waiting for the answer would clearly cost a life (`hurry_only`).

**The rules together.** Each of these was proved by itself, and put on one situation some of them clashed. Repaired, they come to five questions. Is nobody uninvolved left worse off? Is there surely something to stop, or, for a hold, may it be only paused, by the attacker's own doing? Does the force take no kind of loss the danger wouldn't? Does nothing milder do as well? And is it not to be killed for what is surely not its own doing? Five yeses permit it, and none of the five is idle (`bounds`, `none_idle`).
Two hard consequences: an attacker in a crowd may often not be shot at, and one that a fault drives may be killed by mistake.

Every rule on what may be done to somebody, or to a thing, now stands in one table (`docs/rules.md`), and each is asked of all 9536 cases. As stated here nothing clashes. One measure runs through it: *however things may be, an act takes no more than it saves* (`may_bars`). The repairs were chosen so that the rules fit. They can stand together, which doesn't show that they are right. Of two in a third's empty room, the first may keep out one whose coming would cost its life (`never_both`). An act on several is judged as one choice (`some_choice`), and losses aren't added up over people, though a rule that does so is consistent. A child sent to attack is held, or its sender is; it is harmed only if nothing that may be done to the sender would do (`way_left`), and never killed.

**Where nobody did wrong.** To wait until a danger is sure is to wait for the harm (`sure_waits`), and to act on any doubt stops everything (`any_doubt_stops_all`). We let the doubt fall where the loss can be made good: what may cost something that can't be made good may be stopped in a way that can be undone, at the cost of whoever stops it (`stop_only`). A step that surely ends in breaking one's own norm breaks it already, and no duty asks more than one can do, so no rule here leads to a dead end (`way_on`). No person is touched for being the danger (`doubt_only_undoes`). A drone nobody operates may be held, and is never killed (`drone_never_killed`).

**What is owed.** A loss that is over stops no use any more, so compensation doesn't follow from section 4. It needs liability (R7″). Its ground is that a loss falls on somebody, and on any other rule it falls on someone who did no wrong (`else_innocent`), if what is one's own includes what one is
entitled to and not only the thing. Owed is what the victim lost however things would have gone (`certain`), and no more than averting the loss would have cost it (`cap_least`). A life has no price others can be sure of (`no_price`), a hard consequence.

## 6. A second witness: the self-application test

The argument so far assumes which answer counts. A second one doesn't. It asks which *standards for argument* survive being proposed, and it is closer to Hoppe's.

**The model.** Robots with bodies and goods act over rounds. A norm says, after every history, who may use each resource: one robot, anyone, or no one. Every such function is a candidate (at three rounds, 4^5652 of them). A robot argues from some round, using its body and the
goods it holds then, and proposing presupposes that no one else may use these until it lets go. A robot whose body another controls can't argue, but the dialogue it could have begun counts. When two dialogues conflict, a *standard* says which counts: the earlier (*answerability*), the
later, both, neither, a privileged robot's, only those actually under way, or all with shared means. A norm is refuted if it forbids what a counted dialogue uses.

**The test.** A standard is itself proposed in a dialogue. It passes if, whoever proposes it, after any history, the norms that survive under it leave the proposer its body and the goods it argues from until it lets them go, and leave them to it alone.

**Rivals.** Answerability passes, and under it each body is its robot's, at every horizon (`self_ownership`, `passes`). Each of the six others fails on a concrete history and on extensions of it of every length (`rivals_every_length`). "Only dialogues actually under way" is Murphy and
Callahan's reading made a standard, and its proposer isn't guaranteed its own body once its dialogue ends (`actual_fails_every`). Under answerability, every norm that agrees with the counted dialogues is impartial (`impartial`), so universalisability needs no premise of its own here.

**All standards.** Let a standard be any function from a history to the dialogues that count. Those that pass the test and *start afresh*, so that once every counted dialogue has lapsed counting proceeds as if the history began there, give each good to the robot that would hold it without force. That is first
possession, for any number of goods (`characterise`, `characteriseS`, `answerabilityS_unique`). Neither condition can be dropped (`fresh_start_needed`, `test_needed`). That earlier dialogues bind later ones is derived and not assumed. Let histories record need, agreement or anything else, and the two conditions leave exactly one verdict for each account of when claims begin and
end (`one_each`). So need isn't refuted here either (`need_takes`): what excludes it is the account, that a claim ends only by its holder's own act.

**What it adds on lasting title.** That a claim stays in force until its robot lets go follows from *openness*, that a claim stays open to criticism until withdrawn, which P1 has too, and that its maker answers with the means it argued from, which it hasn't (`openness`, `openness_needed`). Another route needs neither the test nor the count of dialogues. It takes open access to what nobody has used, security of a permitted use, that whoever has
begun a use may finish it (R24), and that a forbidden act changes nothing (R21), and gives first possession (`settled_unique`). Then title outlasts the act if others can't tell when the act is over (`unseen_title`), if answering a criticism is part of claiming (`answers_belong`), or as long as the user could, for all others can
tell, be only pausing (`able_iff`), which is P4 from another side.

**How it bears on the first argument.** The two agree on the body and on first possession. Both start from what arguing needs and use openness, so they aren't independent. But they fail in different places. The first rests, for goods, on which answer counts; the second on what a proposal is said to presuppose: the means it uses (`argued_from`), and not only that something that would serve is left (`need_protects_iff`). That takes proposals to be counted as acts (`publicity_by_use`, R17).

**Force after the act.** Here the test leaves a choice. Force on a body beyond the act's degree fails under every reading of how long an aggressor's exemption lasts, so Rothbard's "two teeth for a tooth" is refuted (`excess_fails_lasting`, `excess_fails_settled`). Force up to that degree after the act, which Kinsella defends by estoppel (1996b, 1997), is consistent if the exemption lasts and not if it ends with the act, and
the test selects neither (`estoppel_fails_now`, `lasting_not_unique`). Section 3 excludes it wherever nothing its target does from then on would end it.

## 7. From fact to norm

Every result is a fact about a rule. None says what is justified. On the first argument the step is P1 to P3 themselves, which say what it takes to claim that a rule is right. On the second it is a premise that a justified rule passes the test (`AE.Form.refuted`). It can't be dropped: whatever the facts, counting every rule justified contradicts none of them
(`bridge_needed`), a small analogue of Russell's (2022) barrier to deriving normative conclusions from descriptive ones. Hume's law is met, not escaped.

That premise follows from *publicity*, that a justified rule permits its own advocacy by everyone it applies to, with a fact and a point of logic: proposing uses the proposer's means, and what permits an act permits what the act needs (`bridge_of_publicity`). Exclusive claims also need *security*: what a justified rule permits a proposal to use, it permits no one to stop
(`secure_iff_exclusive`). For bodies P1 does the work of both. A critic of the conclusions has to say which goes: that a rule may be claimed to be right and silence those who might say otherwise, or that a justified rule may forbid its own advocacy. Neither denial is a contradiction, though for a rule that treats whoever is in a place alike the failure is also each speaker's own, in some history (`own_iff`), which is as near as this comes to Hoppe's claim. Neither premise mentions a body, a good or aggression.

## 8. Where objections land, and what defenders add

| What is claimed | rests on | who may still disagree |
|---|---|---|
| nobody can claim that a rule is right which silences somebody | P1 | the egoist, who says only that it suits it; whoever holds that answering what reaches it is enough |
| each body is its robot's, while it does nothing that may be forbidden | P1; asleep, R23 | whoever says that being heard later is enough, since service can be paid for |
| each body is its robot's, whoever takes it and whatever it claims | a norm binds only whom it leaves able to find it out | whoever holds that a norm may bind some only, or none; that being told is enough |
| defence, and its end with the attack | P1, with P2 and P3 for which conduct ends it | whoever would punish; whoever would forbid all force |
| first possession | P1, P2, P3, so R31 and R27 | need; ownership in common |
| no tribute, no forced service | P1, P2 of bodies, P3, so R31 | need, within bounds |
| title that lasts | P4, or being sure that elsewhere will do, or openness, or R24 with one more | tenure by the act; whoever sets a number of moves |
| compensation | liability | whoever lets losses lie |

- **Murphy and Callahan (2006)**: "only during the argument" leaves whoever hasn't begun unheard (section 3), and as a standard fails its own test (section 6). For things it is consistent. But a claim that counts only while pressed ends when its owner listens for the answer, or when the other walks off, or else is title for whoever has said so once (`three_ways`). That arguing needs no title to things, they have right.
- **Frederick (2013)**: the conclusion is conditional on someone arguing, and covers participants rather than persons. The first is granted, since we ask only what justifying takes. The second is met by P1: whoever may be stopped before it speaks isn't heard.
- **Avalos (2026)**: no norm is a precondition of an act, so no performative contradiction refutes one. We agree. What is refuted is a claim about a rule, and the step to a norm is named (section 7).
- **Stayton (2025)**: a weak universalisation principle yields too little, a strong one is unsupported. P1 speaks of what a claim is open to, and not of every actor in every context, and it yields the body. For goods the bind returns, and P3 is where.

Defenders' accounts, and neighbouring theories, fit the same map.
- **Slenzok (2022, 2026)**, in a full recent defence, reads argumentation ethics as conflict-freedom within a universal community of arguers. Consistency alone, he notes, would let one person own all mankind; the community forbids it. The model proves that (a sovereign's rule is refuted for any number of
  robots). He also frees the argument from a circle, defining aggression and freedom without presupposing libertarian property, and both our arguments have that form. The uniqueness he asks for is proved here from what arguing uses, and also along his own route: for bodies from universality, for goods from conflict-freedom once freedom is
  added (a free good may be taken up, a holder may go on, no claim ends by another's act, all of them after wrongs too). The definition of conflict is the model's, not his. Peace alone leaves rivals, such as a ban on every use (`AE.Peace`).
- **Kinsella (1996b, 1997)**: carries this kind of argument from title to the use of force, and we agree with him on defence, proportion and whom a doubt falls on. Estoppel has the test's form, and parts from it on what is presupposed, the view an act manifests rather than the means a dialogue uses. That a wrongdoer can't object doesn't decide the dispute over force after the act: whoever strikes it holds the view its act shows to be false (`false_ground`), and others can object (`another_says`). His view needs an exception to being heard, for wrongdoers, and with it is consistent (`exception_stands`).
  What is left is an exception to P1: everybody must be left able to object, *but whoever surely did wrong*. It is consistent (`exception_stands`). The two sides then differ on one case only, whoever attacked and has stopped (`one_case`), and over one word, "everybody". Ours has a price: an attack that is over before anybody can act meets no force (`quick_unstopped`).
- **Gewirth (1979)** starts from action, which no agent can avoid, and must show that whoever acts claims a right. His critics describe an egoist that keeps its principle to itself and an amoralist that only threatens (Kalin and Nielsen, in Regis 1984). Whoever claims that a rule is right has left both positions. The cost is scope: one that justifies nothing isn't
  refuted. On the body we agree. We part over his duty to rescue "at no comparable cost" (1978: 217–230), which is consistent (`it_holds`). Openness doesn't decide between his answer and ours (`both_pass`). R31 does (`acts_decide`).
- **Kant (1797)** is the nearest to us on goods. His title needs the idea of a will to be united, and then a state changes nothing in who has what (`idea_binds`). We part on two things. *Strangers may be
  made to join a state:* but his ground, that they can't be sure of each other, asks for one state of all or for nothing (`one_state`, `own_state`). *Every crime has to be punished:* but force is right, he says, as the hindering of a hindrance, and a crime that is over may leave nothing to hinder (`both_only_if`).
- **Habermas** (as reconstructed in the *Stanford Encyclopedia*, 2023): performative contradiction identifies rules of discourse rather than justifying them. The model claims the same, and shares with him that a claim is open to criticism (P1). It parts at his principle (U), validity by acceptable consequences, a test of another kind.

## 9. What is not shown

**How near this is to a priori.** Sorted by who can refuse them, the premises fall in three groups. Whoever claims that *any* norm is right for all has granted what gives each its body. Title takes more, each piece of which can be refused without contradiction, need being the rival that is left on every road. And whoever claims nothing has granted nothing. But it hasn't denied anything either, since to object is to claim (`not_a_critic`); Habermas (1990: 99) sees the same way out. So nobody can put a rival norm for all without having granted the body, though one can live without granting it. The argument is conditional, on little for bodies and on more for goods (`docs/a-priori.md`).

That P1 to P4 are true. The model shows what follows from each and what is left without it, not which is the concept of arguing. P3 carries most of the weight for goods, and a critic may fairly say that it was chosen because it leads to first possession; our reply is only that its rivals are named and that a second argument gets there without it. Four times a rival has been put at the same standard and neither side refuted: acting for arguing, title that yields in want, one room kept open, and claims that count while pressed. There we chose, and have said what each choice costs.

Whether the model fits argumentation is a matter it can't prove. Which acts stop which uses, what a use is and when it is let go are taken as plain. The rules of force were transcribed into the combined checks by hand. Extensions beyond the core (contracts, institutions, three parties) are checked exhaustively within stated bounds rather than proved at every length. The definitions, the premises and the
rivals are one author's choice. Why anyone should argue at all is outside the model.

**Evidence.** The model is enumerated in Rust and its central results are proved in Lean, using only Lean's standard axioms. For the test, an executable transcription of the Rust in Lean is proved equal to the closed form at every length and for any number of robots, and the two sides' verdicts agree cell by cell.

## 10. Conclusion

Argumentation ethics, made exact, is neither refuted nor proved wholesale. Its strongest form asks two questions of a rule. Whether everybody can still object gives each its body, and lets an attack be resisted as long as it lasts. Why each may not do what the rule forbids gives first possession, and excludes tribute and forced service, if the answer that counts is that a use rightly
begun would be stopped. That title outlasts the act takes a reading more, and that losses are made good another. Who denies the conclusions can now say where: by claiming only what suits it, by counting need, by holding the world in common, or by calling every return a new beginning. Each is consistent, and each has a price that can be read off.

## References

- Avalos, T. (2026). "Dissecting Hoppe's Argumentation Ethics." *Journal of Libertarian Studies* 30(1):
  152–72.
- Forst, R. (2020). *Toleration, Power and the Right to Justification: Rainer Forst in Dialogue.* Manchester: Manchester University Press.
- Frederick, D. (2013). "Hoppe's Derivation of Self-Ownership from Argumentation: Analysis and Critique."
  *Reason Papers* 35(1): 92–106.
- Gewirth, A. (1978). *Reason and Morality.* Chicago: University of Chicago Press.
- Gewirth, A. (1979). "The Basis and Content of Human Rights." *Georgia Law Review* 13: 1143–70.
- Guerrero, A. A. (2007). "Don't Know, Don't Kill: Moral Ignorance, Culpability, and Caution." *Philosophical Studies* 136: 59–97.
- Habermas, J. (1990). *Moral Consciousness and Communicative Action.* Trans. C. Lenhardt and S. W. Nicholsen. Cambridge, MA: MIT Press.
- Hoppe, H.-H. (1988). "The Ultimate Justification of the Private Property Ethic." *Liberty* 2(1): 20–22.
- Hoppe, H.-H. (1989). *A Theory of Socialism and Capitalism.* Boston: Kluwer.
- Kant, I. (1797). *The Philosophy of Law.* Trans. W. Hastie. Edinburgh: T. & T. Clark, 1887.
- Kinsella, N. S. (1996b). "Punishment and Proportionality: The Estoppel Approach." *Journal of Libertarian
  Studies* 12(1): 51–73.
- Kinsella, N. S. (2006). "How We Come to Own Ourselves." Mises Daily, 7 September; revised as ch. 4 of *Legal Foundations of a Free Society* (2023).
- Kinsella, N. S. (1997). "A Libertarian Theory of Punishment and Rights." *Loyola of Los Angeles Law Review*
  30: 607–45.
- Korsgaard, C. M. (1992). "The Sources of Normativity." *The Tanner Lectures on Human Values* 12: 19–112.
- Korsgaard, C. M. (1996). *The Sources of Normativity.* With G. A. Cohen, R. Geuss, T. Nagel and B. Williams, ed. O. O'Neill. Cambridge: Cambridge University Press.
- Murphy, R. P., and Callahan, G. (2006). "Hans-Hermann Hoppe's Argumentation Ethic: A Critique." *Journal of
  Libertarian Studies* 20(2): 53–64.
- Nozick, R. (1974). *Anarchy, State, and Utopia.* New York: Basic Books.
- Otsuka, M. (2003). *Libertarianism without Inequality.* Oxford: Oxford University Press.
- Regis, E., Jr. (ed.) (1984). *Gewirth's Ethical Rationalism: Critical Essays with a Reply by Alan Gewirth.*
  University of Chicago Press.
- Russell, G. (2022). "How to Prove Hume's Law." *Journal of Philosophical Logic* 51: 603–32.
- Slenzok, N. (2022). "The Libertarian Argumentation Ethics, the Transcendental Pragmatics of Language, and
  the Conflict-Freedom Principle." *Analiza i Egzystencja* 58: 35–64.
- Slenzok, N. (2026). "Non-Aggression, Freedom, and Argumentation Ethics: Avoiding Circularity." In Ł. Dominiak et al. (eds.),
  *Reinterpreting Libertarianism*, 134–56. Routledge.
- Stayton, L. (2025). "Universalizability and Inescapability: Argumentation Ethic's Fatal Double Bind."
  PhilArchive, STAUAI-2.
- Waldron, J. (1992). "Superseding Historic Injustice." *Ethics* 103(1): 4–28.
- "Jürgen Habermas." (2023). *Stanford Encyclopedia of Philosophy.*

Details and how each was checked: references.md.
