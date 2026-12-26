# The strongest criticisms of the model

This page makes the case against the project, as strongly as its author and tools can. It lists only criticisms that hold up
against the definitions as they stand, ranked by how much would fall with them. Objections the model answers are in
[literature.md](literature.md), and unfinished work is in [open.md](open.md).

Each entry gives the criticism, why it is valid, the best reply, and what would settle it. "Valid" means that the point is
correct and not fully answered. It doesn't mean that argumentation ethics is false.

**What a criticism has to show.** There are four kinds, and they owe different things.

1. **A flaw.** A step doesn't follow, two premises clash, a word is used in two ways, or a premise already holds what is to be shown. This owes nothing more. Whoever points it out needs no theory of its own, and may hold any view or none: a proof with a gap has a gap, however bad the
   alternatives are.
2. **A rival.** A premise is denied, and another put in its place. This has to say which rule then passes, and what that rule permits, and it is held to the same questions as the model. [premises.md](premises.md) does this for each premise, with a rule that passes without it. "This premise can be refused"
   is true of every premise of every theory. It counts by what the refusal costs. Rivals are compared by listing what each gives up, and one is worse only if it gives up all that the other does and more; otherwise the lists are put side by side, and the choice is named as one.
   So whoever says that need is a ground of right has to say what makes it one, whose need, against whom, and how others can tell. That need has no proof from first principles doesn't show that the model has one: it rests on premises too, and they are listed.
3. **A verdict that seems wrong.** It counts if it meets the four conditions of #165, and then against the premises taken together.
4. **"No norm binds anybody."** This is outside the project, which asks what a norm for everybody must be like *if there is one* (#213). It isn't refuted here: that it would excuse atrocities shows what it costs, and not that it is false. But three things can be said. That nobody has proved a norm doesn't show
   that there is none. By this view no wrong is done to anybody who is stopped, its holder included. And it is no ground for preferring another theory of what is right, since it tells against each alike.

A small model of its own works out what each kind can achieve, from what a criticism has *shown*: [inquiry](../inquiry/README.md); the criticisms are sorted by it in [sorted.md](../inquiry/sorted.md). By it a flaw rejects, a rival opens a choice, and a verdict that only seems wrong changes nothing until it comes with a rival.

The criticisms below are of the first three kinds.

| # | Criticism | What it threatens | Standing |
|---|---|---|---|
| 1 | The test already contains first possession | the claim to *derive* property (#3, #32) | holds for the test; a second route avoids it, at the price of R17, R23 and R21 (#66, #79); a third, from objections, needs none of the test, and rests on what counts as an answer and on a pause's not ending a use (#194, #195) |
| 2 | Whoever holds nothing has nowhere to argue | universality, or lasting title to all the room | answered for whoever comes with a place or gets one from its maker (#154); holds, as a price the author accepts, for one whose place nobody destroyed or that gave it away: it may use a room that stands empty, until the owner needs it (#246), and has no place that is sure or lasting |
| 3 | From using to having a right | everything, self-ownership included | narrowed: a claim during use rests on security (R19), which for bodies has a ground (#193); title is left to 1 and 5 (#63) |
| 4 | It isn't the speaker's contradiction | the link to Hoppe, Apel and performative contradiction | narrowed: for impartial rules argued for in every history it is each speaker's own (#161); against privilege the ground is equal standing, or that an objection counts whoever raises it (#192), and the papers now say so |
| 5 | "Could have argued" carries the weight | self-ownership outside debate, far goods | met for bodies, by what it is to be heard (#193) and, for a sleeper, R18 or R23; for goods narrowed to one premise, that a permission holds up when contested (R23, #70) |
| 6 | The test forbids defence until it is amended | the claim that one principle gives libertarian law | narrowed: that force may be used follows from the premise that gives title its persistence (R21, #160), killing included (#162), and killing over goods is excluded by R18 and R20 (#164); proportion below killing follows once it is said which losses count (#167); holding an attacker afterwards is defence in doubt (#169); an attacker can be heard by stopping, so defence and its end need no exemption on the road from objections (#196), but a hold that nothing the held one does could end takes a further reading there (#198); what is left rests on R21, R28 and on who bears a doubt (R15) |
| 7 | "The only standard" means the only one of this form | every uniqueness claim | now exact: one verdict for each account of when claims begin and end; the premises, not the test, choose the account (#142); against need, what is left in dispute is a proviso that enough be left (#143) |
| 8 | The law runs out where disputes begin | usefulness as a legal theory | holds |
| 9 | Who is left out | moral adequacy | holds for those known never to argue, accepted by the author (#145); doubt protects whoever may yet (#139); doubt covers whoever looks like someone found to argue (#168); intuitions are now held to one standard, and five count against the model (#165) |
| 12 | Rights that shift with numbers | stability of title, and any duty to provide | met: no title shifts when others come (#138, #154); the price has moved to criticism 2 |
| 10 | The proofs verify the easy part | the weight "mechanized" seems to carry | holds |
| 11 | One author chose the premises, the rivals and the labels | trust in all the classifications | holds until reviewed |

## The foundations

### 1. The test already contains first possession

**The criticism.** The headline result for goods says that first possession is the only verdict to pass the self-application test and
start afresh (#32). But the test, as formalised, reads: *whoever held the good in the first round has it, alone, at every later point
until it lets go.* That is first possession, for first holders. Fresh start then repeats it for later ones.

**Why it is valid.** It is provable. `SelfApplication` is equivalent to the theorem's own conclusion restricted to the first
holder's tenure (`test_is_tenure`). Three contested ideas are inside the definition: priority (the proposer is the *first* holder),
exclusivity ("alone") and persistence ("until it lets go").

The derivation from publicity doesn't remove this. `selfApplication_of_publicity` needs a premise that proposing uses the proposer's good
*at every later point until release*. As a fact about arguing that is false: an argument uses a good while it lasts. Persistence enters
here under the name of use, and what does the work is openness (R13) and the reading of letting go (R5). Drop it, and "whoever holds
it now has it" meets the other conditions (`openness_needed`).

**The best reply.** Every valid proof has its conclusion in its premises. The theorem still shows that nothing weaker is being
hidden, that the rule extends in only one way to later holders, and which premises a critic must reject. That is an *analysis*
of first possession, not a derivation from something more neutral.

**What has been done.** There is now a second route that the criticism doesn't touch (#66). Its conditions speak of single rounds. None says who
was first or how long a claim lasts, and together they fix first possession (`settled_unique`):
- what nobody has used is open to all;
- a permitted use is its user's alone (security, R19), and may go on until its user lets go (R24);
- a forbidden act changes nothing the rule permits (R21, *settled until changed*);
- a permitted user that lets go leaves the good open (R5).

Priority comes from the first two. Persistence comes from two places. After a taking it comes from R21: what outlasts the taking isn't a special power of the first holder, but the
general point that breaking a rule doesn't alter what it permits. Without it, present possession meets the rest (`settled_needed`). During peaceful use it comes from R24,
which this document had hidden inside security until 2026-12-20, when a reader's example showed it: a microphone that is its finder's for ten minutes and then
the next one's. That rule meets all the other conditions, whatever the time (`term_ends`, #78).

R24 can itself be derived (#79). An act of proposing takes as long as it takes, and a rule that permits every act of proposing it sets none an end (`acts_iff`). A set time cuts off
the acts that don't fit into it, whatever it is (`term_cuts`).

**A third route, from objections (#194, #195).** A rule answers to whoever it forbids something, so "why may I not use this?" needs an answer. If the one that counts is "you would stop a use begun when nothing told against it, and not let go", first possession is the only rule, and a taking changes nothing (`title_only`, `force_answers`). R17 isn't used, nor the test.
- *It isn't free of the criticism.* The answer that counts is close to its conclusion. What can be said for it is that its likeliest rival, "you keep me from it", tells against everybody and shuts the thing to all (`shut_out`). Need and ownership in common are left out by R31 and R27, not by the question.
- *Tested (#199).* Need can't just be added. Beside the first answer it shuts the thing to all, the needy one included (`both_shut`); as the only answer it does so wherever two need it (`need_shuts`). It has to override, and then no use is secure where each needs what another has (`always_yields`). What stands is need against somebody who can do without.
- *It isn't a third argument in content.* The answer can be traded for four conditions that name neither an answer nor a first user (`four_conditions`), and they are the second route's. What the question adds is one ground for all four.
- *How long does a claim last?* The rival is that it ends when the act of using does. But whoever ends another's claim has to be sure (#156), and short of the user's word whatever is seen might be a pause. A sign that is never too soon shows only with that word, and that is title (`only_word`); any other cuts off somebody who wasn't finished (`some_cut`).
- *Idle things* may be used by others meanwhile, if they give way (#113). So the rival adds one case only: the user comes back while another is using the thing (`only_on_return`).
- *What it rests on* is a reading: **a pause doesn't end a use**. Whoever says that coming back begins a new use contradicts nothing.
- *Why does a prohibition need an answer at all (#204)?* Being heard doesn't give it: one may be heard and nothing come of it (`heard_unmoved`). But if what a rule says of an act turns only on what tells against it, a rule that forbids one thing for nothing forbids every way of objecting (`answers_follow`). A critic can let something tell *for* an act as well, and permit just what is needed to object (`only_that`).
- *Does openness choose the answer that counts (#205)?* No. It shuts out a mere wish and "not everyone has agreed", which leave nobody a way to object (`wish_silences`, `unagreed_silences`). It stops need at the body (`need_silences`), and title at the castaway with no place of its own (`title_silences`). Above that floor any answer passes (`floor`), and "you have one to spare" passes without having to be bounded (`spare_leaves`). So the criticism stands where it stood: that a rightful use would be stopped is the answer that counts is a premise.
- *Tested (#201).* If any pause ends a use, the other's first reply ends the one an argument is made from (`reply_ends`). If replies are let pass and arguing is treated like other uses (R23), no pause ends any (`from_replies`). So the reading comes to R13(b), and the rival's one way out is the second route's: the argument goes on, and its place doesn't (`elsewhere`).

**What remains.** On the third route, that reading and the choice of what counts as an answer. On the second, that derivation counts proposals as acts (R17). Whoever counts them by content can say that a speaker who is cut off here may go on elsewhere, and then a set
time stands, with no denial of priority, exclusivity or openness to criticism. Nor is R17 enough. Let a thing be its user's until the act it is used for is over, and then open to all.
Every act can be finished, however long, and there is no lasting title (`per_act_unique`, #83). R23 doesn't exclude that rule, since it can treat every act alike, arguing or not
(`per_act_blind`, #84). What excludes it is that others often can't tell whether an act is over, and a rule can't turn on what nobody can find out (R25, `unseen_title`). Where the end is
plain to see, the rule stands (`seen_end_passes`) unless an open claim keeps its means: with both parts of R13 and with R23, title is the only rule (`open_claims_title`, #85).
So the microphone objection, that a claim can stay open while its microphone passes on, now bears on one premise, R13(b). And R13(b) follows from R17 if answering a
criticism is part of the act of claiming, as dialogue logic has it (`answers_belong`, #86). **How acts are counted is the weakest point of lasting title** on this route. The third route doesn't count acts (above). An independent ground exists only where the defence needs the thing itself, a proof on this board or
an object shown (`evidence_lost`, #90), and even there it calls for access and that the thing not be altered while the claim is open, not for title (`access_keeps`, #111). Elsewhere the open room, which answers criticism 2, is just what lets a critic say "answer elsewhere". If a user may
mark a thing as still wanted, the rival is title with an unmarked end read as dropping (`marks_are_title`), so the rest is C7's question. R17, R21, R25 and R13(b) do the decisive work. The conditions are also close to those of the route through freedom (#61), so this is a better
ground more than a new theorem. Legal systems often let long possession settle a matter even if it began in a wrong, and whoever thinks that right will
reject R21. Simmons, who defends historical rights, denies that time by itself can do this (SI1). Waldron (1992) has two arguments. One, that a claim fades as its holder's life goes on without the thing, does let the taking count, and falls with R21. The other is about need: what was wrongly taken can become
justly held when circumstances change, say when all the other water holes dry up. Nine replies that the change gives the taker access and not title (NI2), and Simmons that the
taker still owes for the time before (SI3). On that reading R21 stands, since the taking gains nothing that the same need wouldn't give a stranger (`as_a_stranger`, #230). So this is criticism 9's dispute over need, and not another one. But need would then
limit title, which the model grants nowhere now (R18, #154). The route through the test still has tenure in its wording: of that one, say "characterised by", not "derived from".

**A pause or an end (#125).** The rival has to say when an act is over, and others have to be able to tell. If all they can see fits a use that is only paused, a rule that lets
begun uses be finished can't open the thing, however long nothing is done (`lasts`). That needs neither R13(b) nor R23, only that no use shows its own end short of letting go
(F11). The critic's answer is that a second visit is a new act and that everyone can tell. For a meal finished that is plausible, for a field or a workshop less so. So the weakest point
moves from how acts are counted to a fact about what others can see. Argued case by case (#134), that fact holds just as far as the user could come back: not for one gone for good (`gone_opens`), nor for a use
whose end was plain to all from the start. A plan only the user knows ends nothing (`plan_unseen`).

**A second ground, and its limit (#109).** The open start also follows from impartiality and one premise that names neither security nor liberty: a
justified rule has no idle prohibition, one whose lifting would break none of its other conditions (R30, `tight_start`). That is less close to the
conclusion than R27, but relative to the conditions chosen. And R27 reaches less than ownership usually claims: a thing that holds several users at
once gives title to a place in it, and title to the whole shuts out a newcomer while there is room (`whole_refuses`). An owner that wants the whole
must show that its use fills it: that every use by another would stop one of its own (`whole_iff`, #112). What is built, made or worked throughout
meets that (`work_fills`). Land claimed and mostly left alone doesn't, and the wish to keep others out adds nothing (`bars_fixed`).

**The routes side by side.** Each takes it as a premise that a justified rule meets its conditions. They differ in what they start from and in what they give:

| Route | Rests on | Leave to use | Others must keep off | Lasts when not in use, and after a taking | Can be handed on | Doesn't give |
|---|---|---|---|---|---|---|
| objections (#192–#197) | that objections count whoever raises them; that a prohibition needs an answer, and the one that counts (which leaves out need, R31, and ownership in common, R27); that a pause doesn't end a use, with #156 | yes | yes, since they would stop a rightful use | yes, by the last reading (`only_word`); after a taking by the answer that counts (`force_answers`) | yes, as a release and a take-up | why that answer is the one that counts |
| the self-application test (#32) | the test, which has priority, "alone" and "until it lets go" in its wording; fresh start (R12) | yes | yes | yes, by the wording (`test_is_tenure`) | yes, as a release and a take-up (`gift`) | a derivation: it characterises title |
| the settled rule (#66, #79) | R17, R19, R21, R5; an open start, from impartiality with R27 (and F9) or R30; for uses that end, R25 with F11 or R13(b) | yes | yes, while it is permitted (R19); with nobody arguing, by R23 | yes: in use by R24, after a taking by R21 (`settled_unique`), over pauses for as long as the user could come back (#134) | yes (`kept_or_let_go`) | the whole of a thing that no use fills (`whole_iff`, #112) |
| freedom from conflict (#61) | no two may use one thing; a free thing may be taken up; a holder may go on; a claim doesn't end by another's act | yes | yes | yes, by the last of these (`law_unique`) | a release leaves the thing open | why conflict has to be excluded, and why the last holds: it is close to R21 |
| what evidence needs (#111), of a thing nobody else owns (#170) | R17, R18, R25 | to look, for everyone | only from altering the thing (`access_keeps`) | only until the claim is settled (`access_ends`) | no | title; and nothing at all where a true copy will do (`copy_enough`) |

So all but the last agree on what property is and not on why, and only the last starts from what arguing needs alone. It ends well short of property. What lies between is R21, for a taking, and the count of acts, for a pause.

**Need (#110).** Against "the needy first" the argument has more than impartiality, but not everything. Need nobody else can tell breaks R25, and need
that is only declared collapses into title. Need that is plain to all is excluded by one premise, that a rule look at what robots have done and not at
what they lack (R31), or by R27 (`need_refuses`, #126). A rule that looks at need alone also rewards wasting what one has (`waste_pays`). An egalitarian who denies both isn't refuted here, for the first taking of an unused thing.

**The world in common (#126).** If nothing may be used until all agree, agreeing included, nobody may ever agree (`strict_silent`), so that form fails by itself. With places left free to agree from, it is consistent, and
it closes everything else for as long as one robot is absent or unwilling (`one_missing`). Against that form there is only R30, or R27.

### 2. Whoever holds nothing has nowhere to argue

**The criticism.** Universality says that a justified rule bars no one it binds from arguing for it. Arguing needs room (F3).
Suppose others have title to all the room. Then a latecomer may argue nowhere, except by an owner's leave. So first possession itself
seems to fail universality.

**Why it is valid.** If title lasts in every room, then once one robot has taken them all no other may argue in any, ever, whatever the
rule (`tenure_bars`). This isn't only a lack of means: the rule *forbids* each act of arguing the latecomer could do there. The model didn't
notice, because a *proposal* was defined as something a holder makes. A robot that holds nothing makes none, so universality never spoke for it.

"The owner may let it in" is a weak answer. A slave may also argue by its master's leave, and the model counts that as a refutation of slavery.

**What the author decided (#154).** Nobody has to provide a place. Whoever comes was somewhere, and argues from there; whoever is made has a place from its maker. What a justified rule must not do is deprive a robot of its place, and under the
model's other conditions it can't (`place_kept`). So title may last in every room there is (`all_owned`), and an asteroid that is full is full. The answer has a price: a ship may fail through nobody's act, and its robot then has nowhere to
argue and no claim (`ruined`). A critic who finds that unacceptable has a real point, and the slave's case above is no longer the reply to it: the slave is deprived by its master's act, and the castaway by nobody's. Those aboard another's ship have no place of
their own either, but may not be put out where they can't live (`put_out_only`, #157). What follows is the wider
reading (R18′), which was the model's until then and which a community may still adopt.

**Side by side (#242).** To keep one room open costs one room, however many come (`one_left`), and refuses one taking, the last (`refused_once`). It needs an order for its use and somebody to keep it up, and gives a castaway a voice and nothing to eat. Against it: until a castaway comes, it forbids what nobody minds. So it is a choice, and the author's is R18.
*The best opening for a critic is here.* A norm binds only whom it leaves able to find and check it, whatever others may lawfully do (R38). Does title leave the castaway able? If title binds it, keeping it out takes nothing from it; if not, it does; and R38 fits both (`fits_both`). Read plainly it frees the castaway from title (`plain_reading`). The model reads it by what one is *using*: an act takes from one's being able if it takes a thing that one uses for it, and a castaway outside uses none of the rooms (`kept_out`, #243). That needs no word of title, and can be met for everybody at once (`always_met`), while "it must have what it needs" can't where there is one seat for two (`one_seat`). It is a reading, *decided for now*. About an empty room it says nothing for either side (`idle_silent`), so title there rests on R23 and R35 alone.

*Who has no way to object just now* stays a robot, whatever was taken from it (`faculty_only`, #208). Its silence isn't held against it, its claim stays open, and whoever had a part in its silence owes it a hearing before anything is lost for good (`minimum`). A bystander owes nothing, and that is where a critic will press.

*The starving, where others own all the food (#237).* They may ask, trade and work, and may be kept from what is another's. For a day the model had an exception here (#215): whoever would surely die of being stopped couldn't be stopped. It is *withdrawn* by the author. It measured what force takes with the wrong already done, so breaking a door got its doer what asking couldn't (`got_by_wrong`), and it grew into riders on harm, work and prices (#233–#235). What force takes is now told without the forbidden act (`put_back`). A castaway washed aboard stays safe (`nothing_forbidden`), and nobody is shot over bread (`shot`).

*Can a critic show that this is wrong, and not only feel it (#238)?* Not by the three ways we know. That everyone must be kept able to object holds for no rule if it means whatever happens (`whatever_happens`), and asks for a kidney as well as bread if it means as far as some rule could (`reaches_all`). Refusing contradicts nothing that refusing needs. And what any norm for everybody must be like fits need and title alike (`proves_neither`). *But that last one cuts both ways:* it doesn't show that need doesn't count either. That is R31 (`acts_only`), a premise. So the case doesn't refute the model, and it isn't arbitrary: it shows what R31 costs.

*Six guarantees, not to be confused.*

| Guarantee | Does the model give it? | Against whom | Shown by |
|---|---|---|---|
| Nobody is deprived of the place it has | yes (R18) | everybody, always | `title_stays`, `place_kept` (#154) |
| Leave to argue | yes, from wherever one lawfully is | everybody, always | `self_ownership`, `body_secure` (#193) |
| A place one can reach | no; only where a community keeps one (R18′) | that community | `all_owned` (#154), `forum_secure` (#62) |
| A hearing in time, before what can't be undone | yes, for one that can't object just now | whoever had a part in its silence, and whoever would do the act; no bystander | `minimum` (#208), `before_use` (#210) |
| What one needs to live | no (since #237) | nobody; a guardian owes it to its drone, and whoever holds somebody to the one it holds | `put_back` (#237), `drained` (#200) |
| What was lost is made good | yes, the certain loss | whoever did the wrong or wilfully let it happen, as far as it has anything | `certain` (#115), `neglect_only` (#155) |

A room that stands empty may be used by whoever needs it, until its owner does (#246). That is a leave and no guarantee: there may be no such room, or none within reach, and it ends when the owner comes. The first two are duties to leave alone. The hearing and the making good arise from one's own part in something. The other two would be duties to provide, and there are none, except of makers, of guardians and of whoever has agreed.

*Who has no place, and what follows.* Everyone below keeps its body, may argue from wherever it is, and may take up whatever nobody owns.

| Who | What it may do | Who owes it what | Shown by |
|---|---|---|---|
| comes from elsewhere, with its ship, when all is owned | argue from its ship; land only by leave | nobody owes it a place | `comes_keeps`, `all_owned` (#154) |
| was made or born here | use the place its maker gives it | its maker: a place, and an answer for wilful neglect; if the maker is gone or has nothing, nobody | `maker_supplies` (#138), `who_pays` (#157), `neglect_only` (#155) |
| had its place taken | take it back at any time, and others may help it | the taker: the place, and what was certainly lost with it | `owner_recovers` (#74), `title_stays` (#154), #115 |
| had its place destroyed by somebody's wrong | claim the damage from the wrongdoer's goods | the wrongdoer: the certain loss, in goods. For what was in the place, its owner's word is taken as far as others can't rule it out. If the wrongdoer has nothing, the claim is empty | #17, #115, #170 |
| lost its place by nobody's act | live and argue in any room that stands empty, until its owner needs it; then it may be put back, if surely no worse off than without having come (#246). No room is its own | nobody (**the price**) | `ruined` (#154), `disaster` (#155), `mended` (#246) |
| starving, where others own all the food | ask, trade, work, and take what is given or what nobody owns | nobody owes it food (**the price**); it may be kept from another's, and not shot for it | `put_back`, `shot` (#237) |
| one of several at a well that runs low | draw first, and keep the others off, if it surely came first; otherwise draw, laying no hand on anybody | nobody owes it water | `one_side`, `order_unknown` (#231) |
| lost it while somebody with a part in it could tell, could have averted it and stood by | claim the damage | that one, and no bystander | `neglect_only`, `bystander` (#155) |
| gave its place away | nothing more | nobody | #154 |
| passenger | stay as agreed, and after that until it can be put down where it can live | the owner: what was agreed | `put_out_only`, `who_pays` (#157) |
| castaway taken in, or a child aboard | stay until it can be put down where it can live, even if there isn't air for all | whoever took it in or made it: an answer for wilful neglect | `put_out_only`, `lifeboat`, `air` (#157) |
| stowaway | the same if it may be worse off put out than if it hadn't come; if it surely isn't, it may be put back (#237, #246). And it may be put out where its breathing surely costs the others their lives | nobody owes it anything unless it is locked up; it owes the cost of carrying it | `carried_on`, `air` (#157) |
| anyone, where a community keeps a room open (R18′) | argue there in its turn, and use the way to it | the community: the room and the way | `forum_secure` (#62), `way_secure` (#73) |

*What a claim depends on.* A claim lasts through all of this (`outlasts`). Evidence for it may not: a stranger that has it needn't show it or keep it, since otherwise anyone could freeze another's things by making a claim (`freeze`, #170). Only what is the claimant's own comes back; the rest has to be
arranged beforehand, by copies, witnesses or a ledger's terms.

The price is paid in two rows, by those who lost a place through nobody's act and by those whose maker or wrongdoer has nothing to give.

**What had been done.** The silent assumption was that universality covers only the proposals robots can make *from what they hold*. It has
been replaced by R18, in what is now called R18′: everyone bound by a justified rule must have a secure chance to propose it, at no one's leave. That is what the premise
says in words ("by everyone it applies to"), and a universality that covers owners alone is close to the privilege it was meant to exclude.

The price is exact (#62). Lasting title gives way in one room, and one is enough: a single room open to everyone by turns serves any finite or
countable population, later arrivals included, and first possession stays as it was in all the others (`forum_secure`, `forum_elsewhere`).

| Rule | Title lasts in every room | Everyone has a secure chance to argue | One at a time |
|---|---|---|---|
| first possession everywhere | yes | no | yes, once a room is owned |
| one forum by turns, the rest owned | all but one | yes, after a wait | yes |
| one room shared, the rest owned | all but one | yes, at once | no |

Under R18′ the result is *first possession, except for one room open to all*. The self-application test can't bind in that room, since it would give its first
holder lasting title. That is an exception made by a premise, not something the test finds.

**The best reply to the change.** A rule owes people permission and not opportunity. But here permission is the very thing that is missing.

**What remains open under R18′.**
- *Why the demand binds.* That everyone needs a secure chance is a premise. It isn't proved here, only priced.
- *Repeated demands.* Turns stop anyone from occupying the room, but a hearing also costs whoever has to answer. If each ground is heard once until
  conditions change, hearings are bounded (`hearings_bounded`, #67). Robots that can copy themselves could still multiply turns.
- *Waiting.* Turns delay, and no bound on the delay serves dialogues of every length (`no_bounded_wait`). With a fixed number of robots and a
  cap on length, the delay is bounded (`bounded_wait`). An urgent objection may still come too late.
- *Which room.* If a room is set aside before anyone takes it, nobody loses one. In a world already fully owned it is the room taken last: taking it shut the
  last open one, which was forbidden, so it never became its taker's and no compensation is due (#140, `last_shuts`, `undone`). Every earlier holder keeps
  what it has. Where nobody knows the order any more, a lottery has to choose (`untold_order`), and a buyer in good faith of that room is hit hard.
- *Who goes first.* An impartial rule can't say. Where nothing tells the robots apart, a rule that treats them alike and admits one at a time admits no
  one (`impartial_bars`). The order has to come from outside, by lottery or by arrival. Any order serves everyone, and the rule is impartial once it is
  given (`forum_impartial`). One thing does rank orders (#72). If hearing a case would free a room, then with time for two cases or more every order that hears
  it later is at fault, since hearing it first serves everyone the other order serves and more (`freeing_first`). Only the case next in line may wait
  longer (`one_waits`). This can't be an absolute priority, or others might never be heard (`absolute_bars`), and it needs someone to tell beforehand which cases
  free rooms, which every robot will claim of its own. Otherwise nothing here justifies one order over another.
- *Not every act.* The forum forbids arguing there out of turn. So it gives each robot a chance, not leave for each act, and it is outside R17's count
  of acts as well as the test. The three demands, every act, one at a time, and everyone, can't all be met in one room (`not_every_act`).
- *Fuel.* Turns work because a room is there again afterwards. What arguing uses up needs a reserve: one unit fewer than there are robots, kept back
  from title, serves everyone and lets title last on the rest (`reserve_iff`, #65). Where no reserve was set aside and others own a surplus, R18′ asks
  for some of it. With too little for all, no rule can be blamed (R20, #64).
- *What it does to the rest.* With one room open to all, a holder no longer needs its own in order to argue. Title to the others can't be defended by need
  any more, only by use (R16) or by securing every use (R22, which rests on R23; #70).
- *Getting there.* A forum helps only those who can reach it, so the way to it has to be open too, and can be, by the same turns (`way_secure`, #73). The exception
  is therefore one room and the way to it. Dominiak, a defender of first possession, goes further: title gives way wherever it closes the only way to a place someone may
  use. That needs a further premise, that a permission covers what using it needs. As a general principle it conflicts with the model, since it would open bodies
  as well as land (`step_refuted_body`, #75). Nor is one shut in without a part in it: whoever came by a way and can't leave
  crossed what was another's already, or has let part of the way go since (`shut_in`, #76). A right to pass short of title wouldn't help: two such rights
  collide even where no one owns the land, and one can be shut in by others merely standing there (`at_will_collides`, `ringed`, #77). A right to pass by
  *earlier use* is different, and stands: if one acquires the use one makes and not the whole thing, whoever walked a path before the land was taken may go on walking it
  (`never_closed`, `keep_subject`, #80), as in Hoppe's village. What remains is a price, and the
  model accepts it: a robot that began inside, or came after the land was taken, has the way to the open room, if there is one, and nothing more, and an owner may refuse to
  sell it passage (open question 019). Whoever finds that unacceptable needs a duty toward those in need, which the model doesn't have (criticism 9).

### 3. From using to having a right

**The criticism.** That someone uses a thing to argue shows at most that a justified rule *permits* the use. It doesn't show that everyone
else has a *duty* to keep off. In Hohfeld's terms, a liberty has been turned into a claim-right.

**Why it is valid.** Publicity says "permits", and permissions forbid nothing. A rule that permits everything to everyone permits every
proposal, and lets anyone stop it (`liberty_without_claim`). The step to the concrete test read "permits" as "guarantees, and to no one else".
That was R2. The support offered for it, that only one robot holds a thing at a time (F4), shows that no one else *does* hold it, not that no
one else *may*.

**What has been done.** Three things were run together, and each now has its own premise (#63):

| Step | What it says | What it rests on |
|---|---|---|
| permission | the rule lets you argue from this | publicity |
| claim, while you use it | no one else may stop you | security (R19), with F4 |
| title, after it is taken from you | it is still yours | an earlier dialogue binds later ones (R1), until let go (R4) |

- *R2 is no longer a premise.* Security says that what a justified rule permits a proposal to use, it permits no one to stop. Where one use
  stops another, that is exactly exclusive permission (`secure_iff_exclusive`). Where it doesn't, as with copies or a shared room,
  it isn't (`secure_shared`), which is why ideas can't be owned (#7).
- *A claim isn't title.* Protecting every present use gives first possession as long as no one takes from a holder (`peaceful_title`).
  After a taking it protects the *taker* (`taker_secure`), so it contradicts title there (`security_not_title`).

**The case for security.** A justification that anyone may lawfully cut short can be begun but not given, and a justified rule is one that can be
argued for. This doesn't appeal to avoiding conflict: it speaks of proposals only.

**A ground for bodies (#193).** An objection is heard only if, whatever others lawfully do, some way to make it is left. The body is in every way, so nobody else may use it (`body_secure`), without security or publicity among the premises. For goods this gives nothing beyond a place to argue: whoever is put out of one room can
object from another (`from_elsewhere`).

**For goods, on the road from objections (#194, #197),** a claim comes with the answer that counts: if "you would stop a use rightly begun" tells against whoever would, others must keep off. Then security isn't a premise of its own, and what is disputed is that answer (criticism 1).

**What remains.** Elsewhere, for goods, security is still a premise, and one may reply that permission to argue is all a rule owes. Whoever says so keeps the
refutation of rules that forbid their own proposal, and loses every claim against others, self-ownership included. And the step to title
isn't helped by it. On the route by the test it rests on R1 and R4, so the rest of this criticism moves to 1 (persistence is in the test) and 5 (prevented
dialogues).

### 4. It isn't the speaker's contradiction

**The criticism.** Argumentation ethics gets its force from the charge that *you* contradict *yourself* in denying its norms. In the model,
someone who argues for slavery contradicts nothing. The rule is refuted because it fails its victim.

**Why it is valid.** The project says it outright: the contradiction is "between a norm and someone's counted dialogue, not between a
speaker's words and its act" ([§10](justification/10-rival-accounts.md)). If only the actual speaker counts, the results against privilege
are lost when the privileged speak (`privileged_split`).

It also exposes a tension. The case for counting proposals as acts (R17) appeals to the contradiction between a claim and the act of making
it. An account that has given up the speaker's contradiction can't freely borrow its authority.

**The best reply.** The rule's victim could propose it too, and that proposal would break it, so *some* act of proposing contradicts its
content. But then what condemns the rule is the demand that everyone be able to propose it. That is universality, a moral premise of
equal standing, and not the inescapability of argument.

**What has been done (#161).** The distance is exactly two steps. If a rule treats whoever is in a place alike, and fails anyone, then every speaker's own argument for it contradicts it in some history: the one where the speaker is in that place (`own_iff`). So
the model's test is the speaker's own contradiction, once a rule has to be impartial and is argued for as holding whatever happens (`two_steps`). Hoppe asks for impartiality too, as a first filter. The README and the full paper present the theory
as what follows from equal standing in argument, the short paper as what follows if objections count whoever raises them (below). None says any longer that a defender of slavery refutes itself.

**A ground that needs no equal standing (#191).** To justify a rule *to somebody* has to leave that one what asking and objecting use. Then every rule that fails the test has somebody it can't be justified to: its victim (`someone_left`). Whoever argues for slavery needn't contradict itself, and still can't justify it to the slave. Nor does a reasoned
"why argue?" stand outside: a reason against arguing is given by arguing (`no_standing_reason`).

**Whoever claims nothing (#213).** To take without a word is to claim nothing, so openness doesn't reach it. Binding does (R38): a norm binds only whom it leaves able to find it out and check it. Then any norm that binds everybody leaves each its body, whichever norm is right and whoever claims it (`binds_all`). What is left to the critic is a norm that binds some and puts the others outside it (`outlaw`), who then do no wrong by resisting; or no norm at all, and then no complaint against being stopped either.

**It is no critic that was left unanswered (#265).** To object is to claim. Whoever puts a rival rule for all has granted bodies in putting it (`every_critic`); whoever claims nothing has put none (`not_a_critic`). What it can offer others is its strength, while it has it (`while_stronger`), and a word that tells no more than what pays (`no_word_given`). Our norm protects it all the same.

**"Why should arguing protect?" (#277).** Nozick asks this of every trait: that a being can bind itself doesn't show which limits hold toward it, or why any do (1974: 48–49). The model doesn't say that arguing is precious. The reason lies with whoever claims a rule to be right: the errors of it have to be able to come out, and of all lines one alone lets every objection out and protects nobody idly (`only_line`). It is a threshold and no rank. A being far above us may have a norm that we can't check, and that norm doesn't bind us; if it lets us be used, we do no wrong by it in resisting (`no_right_over`). *What stands:* such a norm can be consistent for those above (`beyond_them`), and whoever claims nothing is given no reason.

**What remains.** Impartiality is a premise, and a moral one. Without it the premise is that what is used against somebody be justified to it (`binds_passes`), which asks less: a privilege used without a word contradicts nothing (`favoured`). Or, instead of either, that an objection counts the same whoever raises it (#192, a reading, adopted): then a rule that fails the test is justified to nobody, the favoured included (`justified_to_nobody`; for goods this takes R17 besides, #193). Or, asking less again, that a claim is open to criticism (R13(a)): if anyone may have an objection nobody else has, whoever claims a rule to be *right* can't claim one that silences somebody (`everyone_needed`, #202). The egoist who owes an answer only to what silences itself is still consistent (`only_told`), and so is one that says only that a rule suits it (`suits_me`). So is one that says it answers whatever reaches it; but by that measure any claim is open whose maker silences everybody (`anything_ready`), and it can't say that nothing stands against its rule, which can be told exactly if everyone is heard (`sure_iff_heard`, #209). Whoever openly claims a privilege, or argues for a verdict here and now and for no rule, contradicts nothing (`named`, `stronger_now`). Against them the theory has equal standing to offer and not
inconsistency. The tension over R17 is eased and not gone: equal standing by itself doesn't ask that every act of arguing be permitted (`not_acts`). That takes the further thought that one act whose own speaker contradicts the rule is enough to refute it.

### 5. "Could have argued" carries the weight

**The criticism.** What someone needs while arguing protects them only while they argue. The model reaches further by counting
dialogues that never took place.

**Why it is valid.** For bodies, the counterfactual dialogue is part of the definitions (R1 for bodies). The rival it answers, on which
only actual dialogues count, is refuted by a test that already guarantees the proposer beyond the debate, so a critic such as Murphy or
Callahan is refuted only after granting the point.

For far goods the modality is doubled: a thing is protected because its holder *could* begin a dialogue in which it *could* serve (R17
with F9). Almost anything could serve in some possible argument, so the premise excludes very little and explains little.

**The best reply.** Without the counterfactual, gagging someone would remove their rights, which is absurd. True, but that supports counting
dialogues that *force prevented*. It doesn't support counting every dialogue that anyone might have begun from any object.

**What has been done.** The second route to title (#66) needs no dialogue that might have been held. A body its robot used first stays its own under
anyone's control, because the control is forbidden and so changes nothing (`body_settled`). Force doesn't gain by lasting (`force_moves_nothing`).

That suggests the limit the criticism asks for: **the dialogue that counts is the objection to a change**, made, or prevented from being made. It is tied to an
actual event, and it is judged by what was settled before the event. A merely possible argument from any object whatever no longer has to count.

**The silent holder.** Is being able to object enough to protect a robot that isn't arguing? The answer is exact (#68): it is, against just those acts that
would stop the objection to them (`objection_protects_iff`).
- *Its body is protected* while it could object, since every way of objecting uses it (`silent_body_protected`). A robot that couldn't object anyway, asleep or
  already silenced, gets nothing from this (`mute_unprotected`).
- *Its goods aren't*, unless someone can object only with them. With a room open to all, nobody needs another (`forum_frees`).

**A better ground.** What is needed is that security, which speaks of proposals, also covers uses nobody is arguing from. Two grounds that look promising
fail. A rule that protects only what a robot is arguing from treats everyone alike and secures every proposal, so universality doesn't exclude it
(`arguing_only_passes`). And it doesn't defeat itself: if everyone argues, everyone keeps what it uses (`all_argue`). What works is a premise about
what arguing is: **it finds out what the rule permits and doesn't change it** (R23). Then whatever is yours while you argue is yours while you are silent or
asleep (`blind_secures`, `sleeper_body`, #70), for bodies and goods alike. No dialogue that might have been held has to count: the verdict is the same, that is all.

**Against its best rival.** Someone may say that arguing is an activity, protected like a court's session while it lasts and no longer. Murphy and Callahan's
objection can be read that way (the reading is ours). The rival is consistent, but it pays twice:
- *Its permissions don't hold up.* Any leave it gives to take a silent robot's thing is gone once that robot contests it (`contested_lapses`). So such a leave
  can never be justified to the one it bears on while it is in force. This also shows how little R23 has to say: it is enough that a permission holds
  when contested (`withstands_secures`).
- *For bodies it fails R18.* A robot that isn't arguing may be taken hold of, and one that is held never starts (`never_starts`). Each step is permitted, and the robot
  never argues.

**Now, and not some day (#210).** To be heard after one has been used is to be heard too late: nothing of the act is otherwise for it (`too_late`), whoever may be gone by then isn't surely heard at all (`sure_only_now`), and the loss is one that nothing undoes (#167, `before_use`). A critic has to hold that a time of service can be made good, as the use of a thing can.

**For bodies, no dialogue that wasn't held (#193).** The criticism says that the counterfactual is written into self-ownership. There is now a road without it. A rule is justified to somebody only if that one can be heard: some way to object, now, is left it whatever others may lawfully do. That asks what the rule *permits*, and not what would have been said in a
dialogue that never took place. Every way uses the body, so nobody else may use it (`body_secure`).
- *Awake and silent* is covered. A rule that gives a body to its robot only while it argues lets others take hold of it before it has said a word, and then it isn't heard. So Murphy and Callahan's reading fails here without counting a possible dialogue, and without R18.
- *Asleep* isn't covered by this alone: a sleeper has no way to object now, whatever the rule. It takes R23, that the verdict doesn't turn on who happens to be arguing (`sleeper_body`), or R18 (`never_starts`).
- *Goods* aren't covered. Whoever is put out of one room can object from another (`from_elsewhere`). Here the road agrees with Murphy and Callahan, that the need to argue gives no title to things.

**What remains.** For goods the rival stands: a robot whose goods are taken while it is silent can still argue, as long as it is left the place it argues from, which R18 sees to (#154). Its defender has to accept permissions
that vanish when questioned, and may say that this is no fault, since the facts have changed: the robot is now arguing. So for the body of whoever is awake the criticism is met by what it is to be heard (#193), and for a
sleeper's as far as R18 or R23 is accepted. For goods the dispute is over one sentence. The route by the test still counts earlier dialogues, and for far goods F9 is still broad: almost
anything held could be argued from.

## The theory's reach

### 6. The test forbids defence until it is amended

**The criticism.** Taken alone, the test protects the aggressor's body as well, so even defence is refuted. Defence returns through two
further readings, enforceability (R6) and the exemption (R7).

**Why it is valid.** The docs state it: without an exemption, the test and enforceability can't both hold. And the exemption is worded "up to the
act's degree, while it acts", so proportion is in the premise before it is in the result (#5). Four readings of its duration survive, and
they disagree on compensation, punishment and restraint.

**The best reply.** Given R6, some exemption is forced, and only one up to the act's degree makes the answer unique (`window`). But
uniqueness is what one hopes for, not evidence that the reading is true.

**What would settle it.** An independent ground for the exemption. Until then, the non-aggression principle *with* a right of defence
isn't a result of the test alone.

**The same amendment, asked for once more (#220).** If an attacker may be stopped, why may it not be punished? The strongest case for that (estoppel, consent by deed, a trial first) comes down to one exception: everybody has to be left able to object, *but
whoever did wrong*. That is consistent if the wrong is sure and isn't defined by the rule itself (`exception_stands`, `sealed`). The two sides differ on one case only, whoever attacked and has stopped (`one_case`). So this isn't settled by a contradiction. It rests on "everybody" in R33.

**Partly met (#94).** With one claim about action, F10 (force against an act falls first on the act, and only what goes beyond it falls on the
rest of the body), the exemption follows from the test: the act uses the victim's means, so no dialogue of the aggressor's presupposes it, and
force that takes only the act takes nothing the test protects. F10 also selects R7's duration, since after the act every rival puts its
force on a body doing nothing wrong. So proportion moves from a normative reading into a claim about what force does. That claim can be
disputed, since a blow isn't measured out to the act it stops, and enforceability (R6) is still a premise. Tested (#96): where force comes in
steps, exact proportion fails and only the least force that stops the act survives, which still permits nothing once the act is over; through an
innocent shield no defence passes at all. And R6 follows too (#97): force that takes only the act takes nothing protected, so the
presumption of liberty (R26) permits it, to anyone. Defence then rests on the test, R26 and F10, with R6 needed again only where F10 fails. A whole-body shove
fails F10 wherever the act is part of what the body does (#101). F7, that restraint only delays a dialogue, would permit it, but then any restraint
while the act lasts passes, so proportion would bind strikes only. The author chose a third reading (R28, #102): beyond the act only
what nothing finer would do, and only while it lasts. With fine force it is proportionate defence. In doubt (#104) it needs a further reading
of "would do": by belief it breaks R25; known to suffice, it can leave a victim undefended; might suffice, it never does. The author adopted the mix (#105): known to suffice where
something is, otherwise might. The second half has since changed (#171): the least that might suffice made a defender rely on what works in few of the ways things may be, and
didn't count what a failure costs it. Now what is milder rules out what is stronger only if it does as well in all of them, for the defender too. No reading that turns on what can be told can always stop the act and also refuse a shove wherever prying
would in fact do (`no_observer_rule`).

**The criticism returns in part (#107).** #94 supposed that an act uses nothing the aggressor's dialogue needs. If a robot argues with its whole
body, they always share something, and then no force that stops the act passes the test (`whole_body`). What lets defence through is a further
premise, now named: what an aggression engages isn't protected while it engages it (R29). It is an exemption again, narrower than R7, since it
needs no scale and proportion follows from it (`except_exact`). But it is normative, and its present tense is what excludes late force
(`lasting_rival`). So defence isn't a result of the test and a fact about force alone.

**Rivals (#116).** Enforceability already asks for some such premise (`enforce_opens`), so the choice is how much. R29 permits any force confined to what the act engages.
A narrower reading, necessity, permits only the least of that which stops the act; it leaves no victim undefended either (`need_stops`), and R29 permits what it
refuses (`wide_spare`). So proportionate defence, up to the act's degree whether needed or not, isn't the only reading that passes.

**Necessity adopted (#118).** The author took the narrower reading: an act doesn't shield what must be taken to stop it (R29 as it now stands). The act's degree is then a
ceiling. In doubt a defender may take up to the least known to be enough, or else whatever nothing milder does as well as (#171), and is judged by what could be told at the time (`doubt_widens`). The
premise asks less than before, and it is still a premise. It also told against the model's own kernel, which removed a killer though disabling would stop it (`removal_excluded`, #121).

**A ground that wasn't made for defence (#160).** R21 says that a forbidden act changes nothing the rule permits. It is what lets title outlast a taking. Read of uses, it also says that an attack can't take away the victim's use of its own.
If nothing but force would restore that use, some force is permitted (`some_force`), and the least will do (`least_keeps`). R21 speaks for the attacker too, but the attacker can keep its arguing by stopping, and the victim has no such way (`both_iff`).
So what isn't protected is arguing while attacking (`attack_unshielded`), and that is R29. The exemption is then no amendment for that part of defence.

What this doesn't reach is force that leaves the attacker no way to argue again. There both can't be kept (`no_way_left`), if the strike is looked at alone (killing is taken up below). A critic may also deny that removing whoever is in the way
is a way of using one's own. The reply is that recovering a stolen thing needs the same step. And R21 now carries title and defence both, so rejecting it costs more, and so does being wrong about it.

**Killing (#162).** What the victim is permitted is conditional: to kill *if* the other does a grave wrong that nothing less stops. Under that rule nobody is killed who does only what it may, so the attacker had its own arguing in its own hands (`both_keep`), and with
least force and a ceiling it is the only rule (`lethal_only`). The robber's "pay or die" isn't like it, since paying gives up what one may keep (`robber`).

What remains is less than before and still real. *How much:* without a ceiling the same argument lets an apple thief be killed where nothing else would stop it (`no_ceiling`). For killing there is now a ground that wasn't made for defence (#164): nobody may be deprived of what it argues from (R18), unless every other choice deprives someone too (R20). So nobody
may be killed over goods (`goods`). Compared kind by kind the same ground reaches lesser force: it may take no kind of loss that counts and
that the wrong wouldn't cause (`proportion`, #167), so a thief may be held and not maimed. What is left to dispute is which kinds count; the author's answer is those that no goods can answer. And a seizure of someone's body may be met by killing where nothing less
stops it, because nobody can see where it will end and the doubt is the attacker's (`open_only`, #166). Some that would have stopped short are killed by that rule, and no rule that goes by what is seen avoids it without leaving a victim to a killer (`either_mistake`). *Afterwards:* holding a killer is taken up below. *No choice:* against a body
that is thrown, faulty or used as a shield the argument gives nothing (`no_choice`). Through a shield the model permits no force, a danger that has done no wrong may be disarmed or held and never killed (the author's decision, #163). Where that isn't enough its victims are lost (`price`), and its guardian may even
resist them (`guardian`). Many will find that hard to accept; the only other choice is to kill someone blameless (`one_or_other`). And a critic may say that a permission lost for good wasn't kept, whoever lost it.

**Holding a killer (#128).** The kernel now holds a killer until the heir pardons it or it is seen to be safe (#169). That is force on a body after the act, which the test with F10 refutes, so it rests on a further premise adopted for this case (R7‴): that the doubt
whether an attack is over falls on the attacker (`doubt_holds`). With the doubt on the others nobody could ever be held (`proof_frees`). A critic may say that here the argument bends to what a community needs.
The limit to killers is open to attack as well (#130). The doubt reaches every aggressor (`all_or_none`). "Until the wrong is settled" would hold one that can't pay (`unsettled_line`), and holding it keeps it from ever paying (`held_never`).
The nearest ground is that a life is at stake, and that reaches an attack that failed as well as one that killed (`stakes_line`). The author has since drawn the line there (#131).

**Holding derived (#169).** If it can't be told whether an attack is over or only paused, holding its doer isn't force after the act but defence in a doubt that its own wrong made (`hold_only`). The line at a life now has a ground too: a hold that the held
can't end takes its body for good, which is too much against anything less (`only_for_a_life`). R7‴ isn't needed for it. The price is unchanged: some are held whose attack is over, and one that nothing could clear is held for good. Kinsella, with Smith, warns that calling a prisoner a "standing threat" may bring punishment in by the back door (KF8). Against one that nothing could clear, that objection stands.

**The rules together (#177).** Each of these results fixes a rule by itself. Put on one situation, nine pairs of them clashed, in 17 of 576 cases, and nobody had seen it. Three repairs end that: bystanders come first (#174); whoever surely attacks a life is taken to do it itself until shown otherwise,
an exception to #156; and a blameless danger may be held while it is surely there, though it did no wrong. What they say then fits into five questions. That they fit together doesn't show that they are right, and the second repair is one more premise that favours whoever defends itself.

**And with help and mere dangers (#185).** The rules on helping one that can't be asked and on dangers that have hurt nobody yet clashed with these in 17 pairs, one of them by a plain mistake: a danger might have been moved from one neighbour to another. With six repairs
none clashes. On a doubt nobody made by a wrong, no person is touched for being the danger, and whatever is done can be undone (`doubt_only_undoes`). The repairs were chosen so that the rules fit, which shows that they can stand together and no more.

**On the road from objections (#196).** There the criticism returns: an attacker's body too is in every way it could object, so as first written that road forbids all defence (`defence_clash`). But an attacker can be heard by stopping. If what must be left is some lawful conduct of one's own, from now on, under which one is heard, then force during the attack leaves its
doer that, and later force doesn't (`defence_open`, `late_unheard`). One question then gives the limit of defence in time. How much force is a further question (#167).
So is what conduct may be asked for: "pay tribute or be seized" leaves a way to be heard as well, by paying. What excludes it is that one may keep what is one's own, and that comes from other premises (#155, #162, #194).
Asked of seizing as well as of using, #194's question excludes it: whoever stops nobody's rightful use may not be stopped (`no_tribute`, #197). That holds only as long as need isn't taken for an answer, which is R31.

**All one's time, but for the defence of the rule (#278).** Friedman's rule (1988) can be argued for without breaking it. As he puts it, whoever objects may be stopped, and then nobody can claim it to be right. If objecting is exempt as well, others can't tell when somebody has finished, and only one that says so can be made to serve (`only_the_willing`). "Object while you serve" is tribute once more, and *it stands* against all but R34 and R35.

**A hold that nothing could end.** #169 holds whoever attacked a life while it is open whether the attack is over, and one that nothing could clear is held for good. Then no conduct of its own ends the force, and by #196 it can't be heard (`late_unheard`). Nearly always there is a way: to give up what the attack needs where others can see it, or to take a guard (`gives_up`, #198), and whoever could and won't is held by its own choice.
Where nothing would show it, every rule that goes by what is seen holds it whatever it does or lets go somebody whose attack goes on (`somebody_left`). There #196 yields, as R18 does by R20. A critic may say that the attack's victim is wronged by the attacker and not by the rule, and that the held one must then go free.

**What ends a hold (#203).** "Until it is seen to be over" was left to judgement. Now it says what has to be seen: that no fault which fits the attack, has a precedent and would have escaped the trials can show where nothing wards it (`held_iff`). Time without an attack doesn't show that (`quiet_rounds`), nor a trial it may have held still for (`holds_still`). A critic can still ask who says which faults have a precedent.

**What remains of the criticism.** Defence no longer rests on premises made for it alone, apart from two. One is that whoever surely attacks a life is taken to do it itself (#177). The other, that whoever did wrong bears the doubt it made (R15), now has a ground made for something else: a wrong changes nobody's entitlement but its doer's, which is why anything is owed at all (#124, #179). It does rest on several: R21, R18 with R20, R28, and a reading of which losses count. The test by itself still forbids it.

### 7. "The only standard" means the only one of this form

**The criticism.** Uniqueness is proved among functions from a *history of holding* to the dialogues that count. Need, consent, intention,
desert, labour, harm and agreement aren't rejected. They can't be stated.

**Why it is valid.** It follows from the types (D2, D3). Egalitarian, sufficientarian and contractualist theories mostly speak about what
the history leaves out, so the theorem has no bearing on them. The richer outcome language helps little: the test is silent on most of
what it adds (`duties_invisible`).

**The best reply.** The limit is stated, and some rivals (need as title, forced sale, levies) are encoded one by one. That is a list of
refuted rules, though, not a uniqueness theorem over the theories people hold.

**Tested (#142).** Histories may now record need, consent or anything else. While a claim begins by holding and ends by letting go, the record changes nothing (`record_idle`). But a rule may also let need or
consent decide when a claim begins or ends. For each such account the test and fresh start leave exactly one verdict (`one_each`), and they rule out no account (`each_meets`). "A claim yields to a taker in need"
passes as well as title does, each by its own lights. So the theorem is stronger than the criticism supposed, since it covers those rivals, and it proves less than its name suggests, since it doesn't choose between them.

What chooses is that a claim ends only by its holder's own act (R13 with R5) and that a rule looks at acts and not at circumstances (R31). With those, title is left, and one open question about handing over (`two_left`). Both are premises. An egalitarian denies them, and the test is no argument against that.

**Narrowed (#143).** Need can't end a claim, if whoever has begun a use may finish it (R24, `need_cuts`), and that comes from publicity and not from property. At the first taking, suppose with the egalitarian that a taking has to leave enough
for those in need. Then "the needy first" forbids more than that condition asks for, and with no idle prohibition what is left is "take what you like as long as enough is left" (`enough_only`). So the two sides part over
the units that others need at that moment, and over nothing beyond them. Against that proviso there are R31 and, since #275, R26 or R27 (`proviso_refuses`), and the ground it has since #239 doesn't reach a condition built into title from the start.

**What the proviso costs (#151).** It holds at the moment of taking only (`later_short`). To be safe against need that comes later, or where need can't be told, a taking has to leave a unit for everyone without one
(`all_without`, `untold_need`), and a newcomer closes what was open (`newcomer_closes`). What arguing uses up a newcomer brings with it or has from its maker (#138, #154). The author keeps R31, by choice and not by proof (R27 tells against the needy first as well, #126, but an egalitarian needn't share it): someone in plain need may see the last unit
taken by one that has plenty.

**Not in bodies (#206).** "You can object with one kidney" doesn't open the way to the other. To take it is to use the body it is in, and that is what every way of objecting uses (`no_part_alone`). Nor is it ever surely to spare (`surely_spare`), and a claim on it is either emptied by whatever its holder does or leaves the holder nothing to do (`guarding_silences`). A part that comes off without touching the rest is as a good, and is left to what follows.

**What such a claim comes to (#207).** If it is to last whatever the holder does, it is a cap: nobody may ever use what is above the bound, in need or not (`bound_iff`). If it takes what is left when need comes, it takes from whoever saved, and nothing from whoever used up all (`saver_pays`). If it binds from when somebody is in need, one in need binds everyone that has to spare, and where somebody always is, it is the cap again (`always_somebody`). None of this contradicts anything. It tells the critic what has to be defended: equal shares, and not help for one in need.

**The duty to rescue (#214).** Gewirth's duty to help at no comparable cost is consistent by his own premises (`it_holds`). It is strained: counted for each act alone it takes everything, and counted in all it is due to one and not to the next in the same need (`each_or_all`, `next_one`). What the search for norms needs shuts out helping at any cost, and leaving those one has put in danger, but leaves his rule and ours alike (`both_pass`). Only R31 decides between them (`acts_decide`). The same sieve presses on title where others own all the food there is (#237, under criticism 2).

**Kant's rival (#216).** That one will alone can't bind others is the strongest Kantian point against first possession. Held together with his view that a first possessor is wronged if disturbed before there is a state, it contradicts itself (`one_will`). He mends it: the idea of a will to be united is enough. Then a state changes nothing in who has what (`idea_binds`), and between any two that meet now his law of goods is first possession, until all agree. What stays in dispute is whether one may be forced to join a state. The ground given for it asks for one state of all or for nothing (`one_state`, `chain`, `own_state`, #217), and "whoever lives here has agreed" doesn't bind whoever would be bound if it refused (`no_way_out`). His duty to punish clashes with his own ground for force where nothing is left to stop (`both_only_if`, #218); as a second principle it is consistent and not derived.

**Can a cap be enforced? (#211)** Yes, and without using anybody: what is above it is left unprotected (`unprotected`). So it isn't slavery, and where somebody resists, title needs force in the same way. Its weakness is in the numbers. A cap that stays leaves somebody without (`fixed_short`); one that serves everybody falls as others come (`arrival_lowers`); and shares by the head reward whoever makes more heads (`heads_pay`), which robots can do quickly. If whoever makes a newcomer has to supply its share, both are cured, and what is left is title from an equal start. So the dispute is over what may be taken at first, where R31 stays a choice (#151).

**An equal start, then title (#212).** This rival stands, and it does better than first possession by whoever is there and slow (`present_served`, `quick_takes_all`). But it has to say who counts. Those there on the day: then whoever comes a day later has nothing, whatever it did (`by_arrival`), so being first decides after all. All who will ever come: then no taking is safe (`no_safe_take`). All so far: then it is the cap that falls. And while things are still being found, no act marks the day (`which_day`). So it doesn't do without chance or precedence, and R31 stays the choice between the two.

**Before any count (#260).** An equal start has to be counted by somebody, and until then something may be used, or nobody could count (`no_day`), and a use that was begun goes on, or the count could be stopped. That is first use, and the egalitarian uses it too. It lasts until the count is surely complete (`still_before`), which in a world with unknown others it never is. In a closed world, where all are known, the equal start stands as before.

**Need against surplus (#200).** For what is already held, one form of need stands as well: whoever lacks what it needs takes from somebody that can do without. It is steady (`steady`) and contradicts nothing. Its price: it drains whoever saves (`drained`); nobody surely can do without unless what it may yet need has a bound
(`no_bound`); and it can't say why one that can spare must give and not another (`why_me`), so it ends in a levy that somebody has to set. Against need that is plain, through no fault, and faces more than anybody could ever use, we had only R31. Since #273 there is more where the thing is already in somebody's rightful use: see below.

**The strongest case for need (#232).** One water hole is left, there is enough for all if everybody drinks sparingly, nobody made the drought, and it is plain to see (Waldron 1992). There most of the replies above fail: one alone can give (`only_one`), nobody saved or wasted, and what is to spare can be measured. Others may drink here too where that takes nothing from the first (`open_anyway`). What is left is the case where the first would have to draw less. Since #237 that holds also where the others die of thirst, so more hangs on R31 here than before.
Need that comes by others' acts, by their coming or their children, is met without R31 (`others_acts`). Need by drought isn't (`drought_left`). There R31 has a ground for whoever grants that a loss lies on whoever's act brings it on another (#239): the drought is nobody's act, and moving its loss is somebody's, who then has to make it good (`must_repay`). So need gets at most a loan by force (`only_a_loan`). Who denies R31 has to say that need excuses the doer (`excused`), or that in want nothing was ever its owner's, or that it makes no difference whose doing a need is.

**The rival at its best (#240).** Title that from the start yields to whoever would surely die without. As stated it lets two have one loaf (`both_may`) and an owner be killed over its bread (`over_bread`). With four additions it doesn't, and then it stands. Side by side:

| | Title | Title that yields in want, mended |
|---|---|---|
| premises of its own | that a rule looks at what was done (R31) | that want counts; an order among those in want; which owner is asked; that waste doesn't count; no killing over it |
| who may starve beside a full store | whoever is given and sold nothing | whoever wasted what it had, or comes after another in want |
| when an owner's leave ends | by its own act | also when nobody did anything (`without_an_act`) |
| whom it falls on | nobody | whoever saved, and not whoever used up |
| what has to be known | what was done | also who is in want, why, and how much is to spare |

Neither list holds all that is in the other, so this is a choice, and the author's is title.

**What the choice comes to (#269).** Take two that want one thing, and what each stands to lose. A rule that treats them alike, always decides and doesn't turn on what they stand to lose is title or its opposite (`first_or_newcomer`). Every other rule lets somebody's leave end though nobody did anything (`ends_by_nobody`): that is giving up R31, whatever the rule puts in its place, and more than R31 if the first had rightly begun (#273). And "need first" is many rules. Those that are fair to more need, keep the first where both lose alike and send nobody round in a ring are *lines*, between which losses need goes before first use. Title is the one that draws none. So a defender has to say where the line is and why there. The best place is death, and we draw a line there ourselves, for what may be done to whoever does a wrong (#164, #167). Here it would take from somebody who did none. That is a reason, and not a refutation.

**What need can't end (#273).** *This corrects what stands above.* Let whoever may begin to argue from a thing finish, whatever happens meanwhile, and let the verdict not turn on who is arguing. Neither speaks of property. Then every use that was rightly begun lasts until its user lets go, and no drought and no illness of another's ends it (`lasts`, `no_matter_what`). So R31 isn't all that stands between title and a title that yields in want. Such a rule also has to let arguing yield to want, or say "finish elsewhere", or take from the silent only, and then an owner keeps its bread by disputing about it (`yielding_cuts`). What R31 alone still leaves out is want that is there before anybody has begun: "what nobody has goes to those in want first" (`need_first_meets`). That takes nothing from anybody. **So whoever speaks for need, and grants that one must be let finish what one rightly began, has a case where things are nobody's, and none to what others have.** This makes no verdict milder. It says better what the hardest one rests on.

**When the want came (#275).** What is left to need is a rule about beginning: what nobody has goes to those in want first, and once taken up it is title. It asks whether the want came a moment before the taking or a moment after (`when_it_came`). If that makes no difference, and whoever rightly begins may finish, want closes a thing to nobody (`want_never_shuts`). *The defender's best answer:* before the taking there was nobody to cut off. That is consistent. It also grants that to have begun outweighs want, which is what first use says. So whoever goes by how much is at stake has no reason to stop at the moment of taking, and whoever stops there goes by who began. And a proviso that a taking leave enough refuses a thing that nobody uses, as soon as it refuses anything (`proviso_refuses`), so R26 or R27 excludes it as well.

**Need read off an act (#264, #268).** Nozick's proviso doesn't speak of lack: *you leave me worse off than if you had never come*. R31 as worded doesn't exclude it. But it settles nothing. If there isn't enough for the uses of both, the owner can say the same of the stranger (`each_other`). If there is enough, the thing is open to the stranger already (`open_anyway`, #232). And with two owners neither can be told so (`neither_alone`). What it has left is that one loss is graver than the other, and that is title that yields in want, above. *A ground for title comes with it, as far as it goes:* a rule that treats both alike and settles every case has to come back to who had the thing before, at the latest where both stand to lose alike (`says_nothing`, `never_alike`). So need can be put before first use, and not in its place.

**Every form of need, and what is left of it.**

| Need as | What becomes of it |
|---|---|
| the only answer | where two need a thing it is shut to both (`need_shuts`, #199) |
| a second answer beside title | nobody may use the thing (`both_shut`, #199) |
| an answer that overrides | everybody takes from everybody (`always_yields`, #199) |
| a claim that starts when one is in need, against who can spare | *stands*, if somebody sets who pays; drains whoever saves (`drained`, `why_me`, #200) |
| a levy | whoever moves a loss owes it back, so a loan (`must_repay`, #239) |
| a loan by force that surely is repaid | *stands*; the owner loses its say (`only_a_loan`, #239) |
| a condition on taking: leave enough | *stands* at the taking; says nothing of who comes later (`later_short`, #143, #151) |
| a condition on title from the start | *stands* with four additions, and whoever wasted what it had still starves (#240) |
| an equal start | *stands* once everyone is counted, and gives nothing to who comes a day later (`by_arrival`, `no_day`, #212, #260) |
| worse off than if you had never come | said by both or by neither (`each_other`, #268); what is left of it is the condition on title from the start |

Five stand. None of them can be added to another without its costs, and each is consistent, so this list doesn't refute need. It says what a defender has to pick.

**What would settle it.** A ground for R31 at that point. An egalitarian who asks for equal shares, and not for enough, has to be met elsewhere (`equal_shares_cut`). Until then, say "the only
verdict on this account of claims", and name the account.

### 8. The law runs out where disputes begin

**The criticism.** Real conflicts turn on credit, promises, fraud, negligence, abandonment, punishment and compensation. On these the model
reports conventions (C1–C15) or rival readings (R7 and its variants).

**Why it is valid.** Each convention passes "in its own job". Put on one history, in all 1024 combinations of ten of them, they showed three faults, which three small repairs end (#153); other faults weren't looked for. Force on common ground is a sound
fallback, but it needs a further premise (R15) to deal with aggressors, the same one that liability needs (#179). Two more gaps matter in practice:
- *What was taken up?* Partly answered (#112): a use takes what others would stop it by using, no less (R19) and no more (R27), so a thing is owned
  whole when its owner's uses fill it. Between its acts the owner may refuse whatever others can't rule out would spoil its use or be in its way,
  and nothing else (#113). What spoils a use is leaving the thing in a state in which that use hasn't been seen to go on (`fit_iff`, #127), up to differences everyone can
  tell are idle. Which those are is still a fact to be put in, and disputes will turn on it.
- *Abandonment.* Letting go takes an act: to do nothing is a sign and no more (`time_or_never`, `doing_nothing`, #227), and is enough where nobody can be left whose the thing is. What counts as such an act is only bounded: a taker's use can't count as the owner's neglect, and a set time out of use cuts off any act
  that pauses longer (#81). Between those bounds it is a convention, and if only an express act counts, what its owner never gives up stays closed for good
  (`dead_hand`), except to uses that spoil nothing and give way (#113). That a lender may have its thing back
  rests on reading R24 of uses in one's own right (#82), which consent to touch requires for bodies and nothing forces for goods (open question 020).
- *Damages.* What is owed is the thing with its growth and the use withheld, and of what hung on choices never made only what was lost however things
  had gone (#115). A victim that would in fact have done better is left short, unless both hand the disputed part to an arbiter (the author's decision, #115) or it was
  insured. The wrongdoer has a reason to agree only as far as closing the matter is worth something to it, say because others won't deal with it meanwhile (`agrees_upto`, #120), and nothing here says what a use is worth in other goods.
- *Why anything is owed.* If the wrongdoer doesn't bear the loss, someone who did no wrong does (`else_innocent`, #124). That is an argument for liability from what a robot is entitled to. Whoever holds that title is
  to things only, and ends with the thing, isn't refuted by it.
- *The rich wrongdoer.* Whoever can pay may wrong others at the price of the certain loss. Kinsella lets the victim sell its right to punish (KF7), and here there is no such right to sell.
- *Orders.* Whether whoever orders, hires or incites answers for what is then done was a convention here (C5). Now everyone that chose the loss owes the whole, if whoever acts through an unknowing hand does the act itself (`each_whole`, #180). That one step is a reading, and who chose what has to be sure, so a careful inciter goes free.
- *A ruinous lie.* A lie that costs someone its work and its friends wrongs nobody, since they were free to leave anyway; only a lie that leads to a wrong does (#180; Kinsella agrees, KG8 and KG9). Many will count that against the approach.
- *Help unasked.* One that can't be asked may be helped, by the least that does, if however things may be it ends no worse off than if left alone (`unasked_only`, #181). It is a reading made for this case, though its measure is #174's. One that would have refused and never said so is saved against its will. A "no" cried out in panic makes the rescuer be sure of the danger (`cry_iff`, #186), and is never doubted for what it refuses, or no refusal would be left (`content_empties`). A child is a drone: its guardian may choose whatever doesn't risk a lasting loss for nothing, and others may step in exactly where it chooses otherwise (`step_in_iff`, #187).
- *Mere danger.* A danger that has hurt nobody yet may be stopped in a way that can be undone, by one who makes it good, for those that didn't agree to it (`stop_only`, #182). That doubt falls where it can be made good follows from the comparison that bounds force, if what may come counts there (`falls_there`, #183). Whoever judges acts and letting be by two measures isn't refuted. The one stopped in vain may be left short, since only certain loss is owed. Whoever does the like to others can't object while it does, since "mine may stay and yours must go" fits no impartial rule (`conduct_iff`, #184). What is the like is a reading: no more in any respect that counts.
- *Several wrongdoers.* Each answers for what its act added to the loss when it was done, and not for what others wrongly do later (`turns_unique`, #123). Whether a victim is owed for a loss it could
  have averted is a convention (C12), and only one reading gives it a reason to avert (`averts_iff`). The author adopted that one (#133): the lesser of the loss and the cost of averting it is owed.
- *Injury and death.* A harm to a body is answered in goods, by the cost of what gives back or stands in for what was lost (#119). What nothing gives back has no price others can
  be sure of, so for pain nothing would have relieved, or a death, the certain loss may be nothing. For pain that something would have relieved, what that relief would have cost is owed for each round it hurt, on the victim's word (#178, the author's decision). A death ends the rounds, so killing can cost less than maiming (`killing_cheaper`). Most readers will count that against owing only what is certain. The kernel gives a killer's estate to the heir, but
  as a rule its members agree to beforehand; an outsider that kills would still owe only what is certain.
- *History.* Title never lapses without release, and a later buyer gets none from a thief (#20). Most land has been seized at some point, so the
  rule may condemn most existing titles without saying whose they are. An owner's silence doesn't mend them (#222). What does in practice is proof: whoever holds a thing is taken for its owner until another title is shown (#15), and for most old seizures none can be (`stays_unshown`). So few holders have to leave. *Worked out in #223:* a thing may be taken back by those among whom its owner surely is, acting together (`who_may_reclaim`), and as less can be told fewer may (`time_narrows`). The rule condemns no title by itself. Where several had uses in one place, each that is sure of its own may have the fence down alone (`own_enough`, #228), and nobody can sell it for the others. Its price is that a people that surely was robbed gets nothing if it can't show its heirs.

**The best reply.** A minimal law that leaves the rest to agreement may be a virtue, and it is an honest report. But then the model
supports a *framework*, and doesn't show that the detailed libertarian code is justified.

**What would settle it.** A joint check with more goods, more events and faults not thought of here, and an account of which changes to a thing are idle. (Titles whose history is lost have one since, #223.)

### 9. Who is left out

**The criticism.** Agents that never argue get no protection at all (#11), and one in need has no claim, not even to the last unit that
would keep it alive to argue (#26). Many will take such verdicts as evidence against the premises.

**Why it is valid.** Standing depends on a capacity to argue, so animals and people with profound and lasting cognitive disabilities have none.
Infants are covered by way of two further readings (R8, R9), and get custody, not rights of their own. The quiet-hours case is a
milder instance: a rule that only limits when one may argue is refuted unless it rests on someone's title (`quiet_hours`).

**What has been done (#139).** Doubt protects many of them: whoever others can't rule out will argue one day is covered, asleep, ill or still growing (`doubt_covers`). One that everyone knows never will isn't:
a rule that forbids nothing idly may not protect it for its own sake (`never_unprotected`). A limit that would have lifted this, keeping R27 and R30 to goods, was tried and withdrawn (#141).

**On infants the criticism fails (#188).** They aren't left out: they are drones, and whoever harms one lastingly wrongs it. Nor is custody an exception made for them. A model with two kinds instead of three contradicts itself: with the robots, no drone may be operated and none ever comes to argue; with the goods, any may be destroyed
(`two_fail`; #11 tests both on histories). Three kinds follow from two facts (`only_three`), for any make of body or mind. Whoever makes or accepts a drone answers for it, a breach ends that, and whoever takes it in may (`willing`, `rescuer`).

**What the author decided (#145).** The line between a body and a good is drawn at arguing. The body of one that never will argue is a good, a human's as much as an animal's. It may be owned, and harm to it wrongs whoever owns or uses it.
The reasons are one simple system for humans and robots, that organs nobody argues with may save a life, that the category changes when new means of arguing come (`category_changes`), and that whoever cares can protect such beings by agreement or
by owning them.

**Side by side (#241).** The rival line is at acting. The two part only over one that acts and surely never will argue (`part_only_never`). Protected as everybody else, a wolf may never be killed, whatever it does (`wolf`), nor an animal be used at all (`no_leave_no_use`). Mended, the rival stands:

| | Line at arguing | Line at acting, mended |
|---|---|---|
| premises of its own | nothing is forbidden that nobody could object to (R30, for bodies) | whoever acts counts, also if bound by nothing; what acting is; a second, weaker kind of protection; who speaks for those that can't |
| the hardest verdict | a conscious human who surely never will argue may be owned | animals may not be harmed for food or medicine, whoever agrees |
| what others have to tell | whether it may yet argue; in doubt it is protected | whether somebody is there |
| classes of beings protected | one | two |

Neither list holds all that is in the other. The author's choice is arguing.

**What remains of it.** All of it, for these beings. Protection by others' care reaches only those somebody cares for. A conscious human who will never argue is not an organ, and the case of the organ doesn't settle that one: the line at acting would permit
the transplant too. How sure "never" must be, and which means count, is partly a convention (C15), and those it is about have no say in it. Kinsella draws the line in nearly the same place (KC6), so this is a criticism of the approach and not of the model alone.

**Narrowed (#168).** "Never" has to be sure, and silence doesn't make it so: patients who gave no sign have been found to follow commands. A doubt counts if somebody that looked so turned out to be able to argue (`precedent_only`), whatever its kind. That covers a conscious
human who gives no sign, and not an organ. It leaves whoever is known to lack what arguing takes. A critic may press how alike two cases must be, since that decides whom it covers (`finest`, `coarsest`).

**The best reply.** A repugnant result isn't a contradiction, doubt covers every case that isn't certain, and a duty to keep such beings alive would be a claim on others' bodies and goods. But the project uses
intuitions when they help, as with the gagged victim in 5, so it can't dismiss them here, and holds them to the standard below.

**One standard for intuitions (#165).** An intuition about a case can't refute a proof. If the verdict is wrong, some premise is (`tells_against`), and the case doesn't say which (`not_which`). One that agrees with the model supports its premises in the same measure. It counts if it
(1) is about a case described in full, (2) doesn't change when those in the case change places (`swapped`), (3) isn't the disputed premise said again, and (4) if nothing can meet it together with another, comes with a reason why the other goes (`not_both`).
What people find wrong is our guess here; no survey was consulted.

| Case | The intuition | For or against the model | Does it count? | What it bears on |
|---|---|---|---|---|
| A gagged victim keeps its rights (5) | it does | for | yes. It isn't the only ground: counting only dialogues that were held fails the test too (`actual_fails_every`) | R1 |
| A sleeper's body may not be taken (#70) | it may not | for | yes | R23, R18 |
| One may defend oneself at all (6) | one may | for | yes | R6, R21 |
| An apple thief may not be killed (#164) | it may not | for | yes, and #162 without a ceiling failed it | R18, R7 |
| One may kill to stop a rape if nothing less does (#166) | one may | for | yes | R15, R25 |
| Organs nobody argues with may save a life (#145) | they may | for | only for a body with nobody conscious in it; it says nothing for the wider line it was used for | the line at arguing |
| A taker gains no right by holding on | it doesn't | for | in part. After a day, yes; after generations many would say otherwise, and then it is R21 said again | R21 |
| **A conscious human who will never argue may be owned** (#145) | it may not | **against** | **yes, in full**, for whoever surely never will; far fewer than it seems, since silence doesn't show it (#168) | the line at arguing, R27, R30; whoever doubts the line has a reason to spare it, and no leave to force others to (#244) |
| **A castaway whose ship fails has no claim** to a place on an asteroid that is all owned (#154) | it has | **against** | **yes, in full** | R18 as against R18′, R31; it may live in any room that stands empty until the owner comes (#246) |
| **Somebody starves beside a full store, and its owner has wronged nobody** (#237) | it has | **against** | **yes, in full** | R31, and that force is measured without the forbidden act |
| **Pain that nothing would have relieved is owed nothing, and so is a death** (#115, #119). Until #178 this held for all past pain | something is | **against** | **yes, in full**; killing outright can even cost less than maiming (`killing_cheaper`) | that only the certain loss is owed |
| **A guardian may kill those who try to save their own lives** from a blameless danger (#163) | it may not | **against** | **yes, in full** | #162 and #163 together |
| Nobody blameless may be killed; nobody may be left helpless (#163) | both | one for, one against | not both, since nothing meets the two (`not_both`). The author keeps the first, because a right is lost only by one's own wrong | #163 |
| Quiet hours that rest on nobody's title are fine | they are | against | in part: most real cases rest on a title | R17 |

So the project can't say that its results fit what people think wherever they are asked. It fits on the core, bodies, theft and defence, and five of its verdicts tell against it. For each the author has chosen the premise over the case, and a reader who weighs them the other way is not
making a mistake in logic. The first is the heaviest, and it bears on a decision and not on a theorem: the line could be drawn elsewhere at the price given in #144.

**What would settle it.** For the five, a premise that gives the other verdict without losing the core. For the standard itself, the judgement of someone who doesn't share the project's conclusions.

### 12. Rights that shift with numbers

**The criticism.** If what others owe me depends on how many of us there are and how much there is, my rights change when someone arrives, or when
something is destroyed, though neither I nor my neighbour did anything.

**Why it is valid.** A reserve just large enough is too small after one arrival (`reserve_arrival`), so title that was safe yesterday may have to give way
today. Someone could bring this about on purpose, by building more robots or by using things up, without aggressing against anyone. And someone has to decide
who is counted. Where there is too little for all, the theory falls silent just where a rule is needed most: it can't choose, and no impartial rule can
(`impartial_serves_none`).

**The best reply.** The instability is confined to claims to be provided with something. Self-ownership and claims against interference
can be met by everyone at any level of supply, and whoever comes keeps the place it came with (#154). Conditional rights are also familiar: the theorem
is fixed, and only the facts change.

**What has been done (#138).** If nobody's title may shrink by another's act, whoever makes a newcomer supplies the unit it needs (`maker_supplies`), and then the reserve is never too small (`reserve_kept`), so nobody
can dilute the others' title by building robots. Where there is too little, serving claims in the order they arose is the only full division in which an arrival takes nothing from those already there (`turn_unique`).

**Met (#154).** A newcomer that nobody here made came with a place of its own, and no owner has to find it another. So no title shifts with numbers. The cost is on the other side: one whose maker has nothing, or whose place is destroyed, has no claim,
which many will find as hard as shifting rights.

## The method

### 10. The proofs verify the easy part

**The criticism.** Lean guarantees that the conclusions follow. Hardly anyone disputes that. They dispute the premises and whether the
definitions mean what the prose says, and Lean is silent on both.

**Why it is valid.** The normative step is short: the bridge from publicity is a few lines of logic about an undefined predicate,
`Justified`. A count of theorems says nothing about its truth, and may lend it credit it hasn't earned. Independence results have the same limit:
a countermodel shows that a premise isn't idle, not that it is right. Criticism 1 is easy to miss for the same
reason: the theorem is correct.

Nor do the engine's results bear on justification. They show what follows if most agents obey, force works and records are shared. The
move from robots to people is an inventory of differences, not a proof ([§11](justification/11-transfer.md)).

**The best reply.** Formalising forces every premise into the open, and it has exposed errors, this page's among them. That is a real
gain in clarity, not in support.

**What would settle it.** Lead with the handful of premises, and mention the number of theorems last. The short paper now does: five premises carry it, each with the rival left if it goes.

### 11. One author chose the premises, the rivals and the labels

**The criticism.** The same project picked the readings, invented the rivals they beat, and decided whether each choice is a fact, a
reading or a convention. The results it wanted were known in advance.

**Why it is valid.** Labels matter: a "fact" looks safe, a "convention" looks harmless. Criticism 1 shows one label that is wrong, the use premise
in its standards form. R16 was described as needing no further premise until R17 was named. The repository records no review by an outside
specialist, and the drafting and much of the internal criticism, this page included, were done with AI models, which can share blind
spots and can be too agreeable.

**The best reply.** Everything is public and rerunnable, rivals are searched exhaustively within bounds, and corrections are recorded. That
makes the work checkable. It doesn't make it checked.

**What would settle it.** Reviews by a Lean expert on the definitions and by a philosopher unsympathetic to argumentation ethics, with the
objections published alongside.

## What survives

If all of this is granted, what remains is still worth having, but it is narrower than "libertarian law derived from argument":
- a precise *conditional*: given equal standing to argue, security, openness and fresh start, first possession is the only
  verdict on a history of holding;
- a map of which premise each libertarian claim costs, including claims libertarians take as obvious;
- refutations of some rules, such as slavery for all, that, given the bridge, hold under every reading of refutation considered
  (`forbid_all_refuted_every_way`).

**Lasting title, premise by premise.** The second route gives first possession, lasting until its holder lets go (#66, #71, #79, #83–#86). Each row is one premise:
the rule that remains without it, which meets all the others, and the theorem that shows it. A critic who rejects lasting title has to accept one of these rules.

| Without | What remains | Shown by |
|---|---|---|
| R19, security | permission to use a thing, but no claim against being stopped | `liberty_without_claim` |
| R21, settled until changed | present possession: after a taking, the taker holds | `settled_needed` |
| R17, acts counted as acts | a thing for a set time, then the next robot's | `term_ends` |
| R17, acts finished unbroken | turns that keep coming round, if an act may be resumed | `resumed` |
| R25, what others can tell | a thing until the act is over, though no one else can tell when that is | `cant_tell`, `per_act_unique` |
| R13(b), or answers counted as part of the claim | a thing until the act is plainly over, then open to all | `answer_apart`, `seen_end_passes` |
| R23, arguing finds | a thing only while its user argues from it, which ends when the user listens or the other walks off, or else is title for whoever has said so once (#245) | `arguing_only_passes`, `three_ways` |
| R5, letting go only by dropping or giving | possession as title, a holder losing title by losing hold | `r5_needed` |
| R26, the presumption of liberty (from which, with impartiality, the open start follows, #95; itself R27, publicity yielding only to security, with F9, #100; against R27's rivals, the world owned in common is excluded by R27 alone, and need by impartiality blind to need, #103) | nobody may take up what nobody has used; impartial, and the open room keeps arguing possible | `none_rival` |
| the open start, against a draw | a lottery before anyone uses the thing; not impartial | `lottery_meets`, `lottery_partial` |
| C7's reading, an unmarked end not letting go | with marks: title, an unmarked end being read as dropping | `marks_are_title` |

R24 isn't in the table, since it follows from the others (#79). For bodies the table is shorter: under the rival to R23 a robot can be kept from ever arguing (`never_starts`).

**Where to start.** On the road from objections, two: whether an objection counts for whoever raises it (#192; 4), or, for whoever claims that a rule is right, whether a claim is open whose own rule keeps objectors silent (#202), and whether "you would stop a use rightly begun" is the one answer that counts (#194, #197; 1). On the other routes, the premises the answers have added: whether a permission has to hold up when contested (R23; 3 and 5),
whether proposals count as acts, so that no rule may cut one off (R17, R24; 1), whether a claim open to criticism keeps the means it was made with (R13(b), open question 021; 1), and whether a forbidden act can ever settle a matter (R21; 1). Criticism 4 otherwise rests on impartiality (#161). Criticism 12 is met (#154), and its price has moved to 2.
