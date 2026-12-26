/-
Which criticisms of a proposed ethic count? This file stands alone and imports nothing.

`W`: the ways things may be, for all that has been shown so far (`may`). `P`: proposals. `right w p`: if things are so, `p` is an ethic for everybody. In some ways things may be no proposal is.
What a criticism has *shown* is a condition on `W`: it says which ways are left.
-/

namespace Inquiry

variable {W P C : Type}

/-- A criticism **decides against** `p` if `p` isn't right in any way things may be that agrees with what it has shown. -/
def Decides (may : W → Prop) (right : W → P → Prop) (shown : W → Prop) (p : P) : Prop := ∀ w, may w → shown w → ¬ right w p

/-! ## Which criticisms a proposal has to be rejected for -/

/-- **One standard is left.** Let a standard never reject a proposal that may be right for all that was shown, and always reject one that was shown not to be. Then it rejects for deciding criticisms and for no others. -/
theorem one_standard (may : W → Prop) (right : W → P → Prop) (rejects : (W → Prop) → P → Prop)
    (safe : ∀ shown p, rejects shown p → ∀ w, may w → shown w → ¬ right w p)
    (acts : ∀ shown p, Decides may right shown p → rejects shown p) :
    ∀ shown p, rejects shown p ↔ Decides may right shown p := fun s p => ⟨safe s p, acts s p⟩

/-- **"It could be wrong"** decides nothing, as long as it could also be right. -/
theorem could_be_wrong (may : W → Prop) (right : W → P → Prop) (shown : W → Prop) (p : P) (w : W) (m : may w) (s : shown w) (r : right w p) : ¬ Decides may right shown p := fun d => d w m s r

/-- **Showing nothing hits everything.** A standard that rejects a proposal for a criticism that shows nothing about it, and treats proposals alike, rejects every proposal, the right one included. -/
theorem nothing_hits_all (rejects : (W → Prop) → P → Prop) (alike : ∀ p q, rejects (fun _ => True) p → rejects (fun _ => True) q) (p : P) (h : rejects (fun _ => True) p) : ∀ q, rejects (fun _ => True) q := fun q => alike p q h

/-- **The machine.** It makes every criticism against every proposal. If being made were enough, none would be left; so that somebody has made a criticism says nothing. -/
theorem machine (made : C → P → Prop) (out : P → Prop) (enough : ∀ c p, made c p → out p) (all : ∀ p, ∃ c, made c p) : ∀ p, out p := fun p => let ⟨c, h⟩ := all p; enough c p h

/-! ## What a rival does -/

/-- **A rival alone rejects nobody.** If standing beside a rival put a proposal out, it would put the rival out as well. -/
theorem rival_alone (rival : P → P → Prop) (out : P → Prop) (symm : ∀ p q, rival p q → rival q p) (enough : ∀ p q, rival p q → out p) (p q : P) (h : rival p q) : out p ∧ out q := ⟨enough p q h, enough q p (symm p q h)⟩

/-- **It ends "only".** If another meets the same standard, the proposal isn't the only one that does. -/
theorem not_only (meets : P → Prop) (p q : P) (ne : q ≠ p) (h : meets q) : ¬ ∀ x, meets x → x = p := fun only => ne (only q h)

/-! ## What a criticism need not bring -/

/-- **It narrows the search by itself**: with a proposal gone that was decided against, there are fewer, and whichever is right is still there. -/
theorem narrows (may : W → Prop) (right : W → P → Prop) (shown : W → Prop) (out : P → Bool) (just : ∀ p, out p = true → Decides may right shown p) (l : List P) (q : P) (inL : q ∈ l) (gone : out q = true) :
    (l.filter fun p => !out p).length < l.length ∧ ∀ w p, may w → shown w → right w p → p ∈ l → p ∈ l.filter fun p => !out p := by
  constructor
  · exact List.length_filter_lt_length_iff_exists.mpr ⟨q, inL, by simp [gone]⟩
  · intro w p m s r h
    refine List.mem_filter.mpr ⟨h, ?_⟩
    cases e : out p with
    | false => rfl
    | true => exact absurd r (just p e w m s)

/-- **To ask for a repair shelters what can't be repaired.** If a proposal went only when somebody has a better one, a proposal shown to be wrong would stay for as long as nobody has. -/
theorem repair_shelters (may : W → Prop) (right : W → P → Prop) (shown : W → Prop) (repair : P → Prop) (out : P → Prop) (only : ∀ p, out p → Decides may right shown p ∧ repair p) (p : P) (none_ : ¬ repair p) : ¬ out p := fun o => none_ (only p o).2

/-! ## Ending the search -/

/-- **"There is none"** takes as much as deciding against every proposal there could be. -/
theorem none_is_all (may : W → Prop) (right : W → P → Prop) (shown : W → Prop) : (∀ w, may w → shown w → ¬ ∃ p, right w p) ↔ ∀ p, Decides may right shown p :=
  ⟨fun h p w m s r => h w m s ⟨p, r⟩, fun h w m s ⟨p, r⟩ => h p w m s r⟩

/-- **"There are no norms, so you ought to stop"** asks for a norm. -/
theorem no_norm_no_stop {N : Type} (binds : N → Prop) (none_ : ∀ n, ¬ binds n) (stop : N) : ¬ binds stop := none_ stop

/-- **What takes away its own ground.** If a criticism can be shown only where something holds, and says that it doesn't, it can't be shown. -/
theorem undercut (shown holds : Prop) (needs : shown → holds) (says : shown → ¬ holds) : ¬ shown := fun s => says s (needs s)

/-! ## What the search asks of people -/

/-- **Nobody has leave to hinder it.** If a norm binds only whom it leaves able to look for it and check it, whatever others may do, then under no norm that binds `p` may anybody do what makes `p` unable. -/
theorem no_leave_to_hinder {N A : Type} (binds : N → P → Prop) (may : N → A → Prop) (unable : A → P → Prop) (found : ∀ n p, binds n p → ∀ a, may n a → ¬ unable a p) (n : N) (p : P) (b : binds n p) (a : A) (h : unable a p) : ¬ may n a := fun m => found n p b a m h

/-- **Not yet a duty.** If some ethic that may be right asks for a thing, and another that may be right doesn't, then that it is asked hasn't been shown. -/
theorem not_yet_a_duty {N A : Type} (mayBe : N → Prop) (asks : N → A → Prop) (a : A) (n : N) (m : mayBe n) (no : ¬ asks n a) : ¬ ∀ n, mayBe n → asks n a := fun h => no (h n m)

/-- **An ethic that forbids the search binds nobody.** A norm that can be found only by breaking it isn't left to be found. So if a norm binds only where looking for it is permitted, looking is wrong by none that binds. -/
theorem looking_is_never_wrong {N : Type} (binds : N → P → Prop) (letsLook : N → Prop) (found : ∀ n p, binds n p → letsLook n) (n : N) (p : P) (b : binds n p) : letsLook n := found n p b

/-- What one answers for: a norm it broke, and knew, or could have found, having seen that there may be one, and didn't look for. -/
def AnswersFor {N : Type} (broke known findable : N → Prop) (saw looked : Prop) (n : N) : Prop := broke n ∧ (known n ∨ (findable n ∧ saw ∧ ¬ looked))

/-- **To look never makes one answer for more, as long as it teaches nothing one couldn't have found** (`known` is the same on both sides; else see `told_more`), and not to look may, once one has seen that there may be something to find. -/
theorem looking_excuses {N : Type} (broke known findable : N → Prop) (saw : Prop) (n : N) : (AnswersFor broke known findable saw True n → AnswersFor broke known findable saw False n) ∧ (broke n → ¬ known n → findable n → saw → AnswersFor broke known findable saw False n ∧ ¬ AnswersFor broke known findable saw True n) := by
  simp only [AnswersFor, not_true_eq_false, and_false, or_false, not_false_eq_true, and_true]
  exact ⟨fun h => ⟨h.1, Or.inl h.2⟩, fun b k f s => ⟨⟨b, Or.inr ⟨f, s⟩⟩, fun h => k h.2⟩⟩

/-- **It never crossed its mind**: whoever didn't know the norm, nor that there may be one, doesn't answer for not having looked. -/
theorem never_saw {N : Type} (broke known findable : N → Prop) (saw looked : Prop) (n : N) (k : ¬ known n) (s : ¬ saw) : ¬ AnswersFor broke known findable saw looked n := fun h => h.2.elim k fun f => s f.2.1

/-- **Told more.** Whoever looks may be told what it couldn't have found alone. If only what one can find alone counts, it then answers for more than had it not looked. -/
theorem told_more {N : Type} (broke known alone told : N → Prop) (saw : Prop) (n : N) (b : broke n) (k : ¬ known n) (a : ¬ alone n) (t : told n) :
    AnswersFor broke (fun n => known n ∨ told n) alone saw True n ∧ ¬ AnswersFor broke known alone saw False n :=
  ⟨⟨b, .inl (.inr t)⟩, fun h => h.2.elim k fun f => a f.1⟩

/-- **Not to listen gains nothing.** What one would be told if one listened can be found, by listening. So whoever saw that there may be something to find answers for it either way. -/
theorem not_listening {N : Type} (broke known alone told : N → Prop) (saw : Prop) (n : N) (s : saw) (h : AnswersFor broke (fun n => known n ∨ told n) (fun n => alone n ∨ told n) saw True n) :
    AnswersFor broke known (fun n => alone n ∨ told n) saw False n :=
  ⟨h.1, h.2.elim (fun k => k.elim .inl fun t => .inr ⟨.inr t, s, not_false⟩) fun f => absurd trivial f.2.2⟩

/-- **Nobody can be told to be the one that is needed.** If for all that was shown it may be the one or the other who finds it, that it is any one hasn't been shown. -/
theorem nobody_is_the_one (finds : W → P) (shown : W → Prop) (w w' : W) (s : shown w) (s' : shown w') (ne : finds w ≠ finds w') : ¬ ∃ p, ∀ v, shown v → finds v = p := fun ⟨_, h⟩ => ne ((h w s).trans (h w' s').symm)

/-- **A duty to stay alive brings back leave to take.** If one has to do whatever its staying alive takes, may do what it has to, and only taking another's bread is left, then it may take it. -/
theorem must_live_may_take {A : Type} (must may keepsAlive : A → Prop) (live : ∀ a, keepsAlive a → must a) (can : ∀ a, must a → may a) (take : A) (only : keepsAlive take) : may take := can take (live take only)

/-! ## A criticism over time (exchange.md) -/

/-- **Not refuted yet isn't binding.** If whatever isn't refuted binds, and two proposals that aren't refuted ask for an act and for leaving it undone, then one has to do what nobody can. -/
theorem both_unrefuted {A : Type} (refuted : P → Prop) (asks forbids : P → A → Prop) (must mustnt : A → Prop) (binds : ∀ p a, ¬ refuted p → (asks p a → must a) ∧ (forbids p a → mustnt a)) (p q : P) (a : A) (np : ¬ refuted p) (nq : ¬ refuted q) (x : asks p a) (y : forbids q a) :
    must a ∧ mustnt a := ⟨(binds p a np).1 x, (binds q a nq).2 y⟩

/-- **A task without end.** If only a finding ends the search, and there is nothing to find, it never ends. -/
theorem endless (ended found : Nat → Prop) (flawed : Prop) (only : ∀ t, ended t → ∃ s, found s) (honest : ∀ t, found t → flawed) (sound : ¬ flawed) (t : Nat) : ¬ ended t := fun e => let ⟨s, f⟩ := only t e; sound (honest s f)

/-- **What is shown is shown for all.** If what one is held to turns only on what has been shown, the critic that found the flaw is held to just what a bystander is. -/
theorem shown_for_all {S Q : Type} (held : S → Q → Prop) (reasons : ∀ s p q, held s p ↔ held s q) (s : S) (critic bystander : Q) : ¬ held s critic ↔ ¬ held s bystander := not_congr (reasons s critic bystander)

/-- **What doesn't rest on it still stands.** What every proposal that may be right says is still said by each that is left when some are gone. -/
theorem still_stands {A : Type} (mayBe out : P → Prop) (says : P → A → Prop) (a : A) (all : ∀ p, mayBe p → says p a) : ∀ p, mayBe p ∧ ¬ out p → says p a := fun p h => all p h.1

/-- **Each unfit for the other.** If to deny a thesis were enough to count as one that can't follow reasons, of two that deny each other's neither could be heard. -/
theorem each_unfit {Q T : Type} (denies : Q → T → Prop) (unfit : Q → Prop) (byThesis : ∀ q t, denies q t → unfit q) (p q : Q) (t u : T) (x : denies p t) (y : denies q u) : unfit p ∧ unfit q := ⟨byThesis p t x, byThesis q u y⟩

/-! ## What nobody can decide -/

/-- **It may stay undecided.** Where a proposal is right in one way things may be and not in another, and what is shown fits both, no standard both spares it if it is right and rejects it if it isn't. -/
theorem undecided (right : W → P → Prop) (shown : W → Prop) (rejects : (W → Prop) → P → Prop) (p : P) (w w' : W) (r : right w p) (n : ¬ right w' p) (s : shown w) (s' : shown w') :
    ¬ ∀ v, shown v → (rejects shown p ↔ ¬ right v p) := fun h => (h w s).1 ((h w' s').2 n) r

/-! ## Criticisms that hit every alternative (common.md) -/

/-- **None is left out, so not all can go.** If the alternatives are listed so that in every way things may be one of them is right ("there is none" being one of the list), nothing that may be so decides against them all. -/
theorem not_all_decided (may : W → Prop) (right : W → P → Prop) (shown : W → Prop) (listed : ∀ w, may w → ∃ p, right w p) (w : W) (m : may w) (s : shown w) :
    ¬ ∀ p, Decides may right shown p := fun h => let ⟨p, r⟩ := listed w m; h p w m s r

/-- **All but one.** What decides against every alternative but one shows that this one is right, "there is none" as well as any other. -/
theorem all_but_one (may : W → Prop) (right : W → P → Prop) (shown : W → Prop) (listed : ∀ w, may w → ∃ p, right w p) (q : P) (others : ∀ p, p ≠ q → Decides may right shown p) :
    ∀ w, may w → shown w → right w q := fun w m s =>
  let ⟨p, r⟩ := listed w m
  Classical.byContradiction fun n => others p (fun e => n (e ▸ r)) w m s r

/-- **What hits all prefers none.** Whether everything that hits `p` hits `q` as well is the same question with the common criticisms left out. -/
theorem common_cancels (hits : C → P → Prop) (p q : P) : (∀ c, hits c p → hits c q) ↔ ∀ c, (¬ ∀ r, hits c r) → hits c p → hits c q :=
  ⟨fun h c _ => h c, fun h c x => Classical.byCases (fun all : ∀ r, hits c r => all q) fun n => h c n x⟩

/-- `Under reason b k`: from `k` one comes to `b` by asking for reasons. -/
inductive Under {K : Type} (reason : K → K → Prop) : K → K → Prop
  | here (k : K) : Under reason k k
  | next {b r k : K} : Under reason b r → reason r k → Under reason b k

/-- **Every claim comes to an end somewhere.** If reasons don't go round or back without end, whoever keeps asking comes to a claim that has none given for it: below "there is no ethic" as well as below any ethic. -/
theorem comes_to_an_end {K : Type} (reason : K → K → Prop) (ends : WellFounded reason) (k : K) : ∃ b, Under reason b k ∧ ∀ r, ¬ reason r b :=
  ends.induction (C := fun k => ∃ b, Under reason b k ∧ ∀ r, ¬ reason r b) k fun x ih => by
    rcases Classical.em (∃ r, reason r x) with ⟨r, h⟩ | n
    · obtain ⟨b, u, last⟩ := ih r h
      exact ⟨b, .next u h, last⟩
    · exact ⟨x, .here x, fun r h => n ⟨r, h⟩⟩

/-- **One goes without.** Two want a thing that only one can have: under any rule, and under none, somebody goes without. -/
theorem one_goes_without (gets : Bool → Prop) (one : ¬ (gets true ∧ gets false)) : ∃ q, ¬ gets q :=
  Classical.byCases (fun h : gets true => ⟨false, fun k => one ⟨h, k⟩⟩) fun h => ⟨true, h⟩

/-- **One or the other.** The first has the thing and doesn't need it; the second needs it to live. However it ends, the one dies beside what another could spare, or the other loses what it had though nobody did anything. -/
theorem one_or_the_other (firstKeeps dies loses : Prop) (keeps : firstKeeps → dies) (yields : ¬ firstKeeps → loses) : dies ∨ loses := (Classical.em firstKeeps).imp keeps yields

end Inquiry
