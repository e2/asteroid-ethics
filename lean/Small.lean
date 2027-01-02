/-! # The small model, in one short file

What docs/core.md says of bodies, goods and force, for a reader who has an afternoon. Nothing is imported, and nothing here is used by Justify.lean, which proves most of this in other words, and much more. `lean Small.lean` prints the axioms at the end and nothing else.

**How to read it.** Every premise is a hypothesis of the theorem that uses it, or one of the six definitions that `Goods` puts together, or a line of `Supposed` in part 6. Nothing is assumed anywhere else. So three questions are to be asked of each part:
1. Does the premise say in symbols what the sentence above it says in words?
2. Is a premise so strong that it is the conclusion over again?
3. Is there anything that meets all premises at once? (`title_meets_them` for goods, `somebody_is_heard` for bodies.)

| Part | Sentences of core.md | What follows |
|---|---|---|
| 1. The body | 1 | `hears_everyone`, `body_is_its_own`, `no_part_of_it` |
| 2. Why be heard | 1, for whoever says that it has *found* its rule right | `must_hear_everyone` |
| 3. Goods | 2, 3, 4 and 6, and that at the outset a thing is open | `title`, and from it `nothing_from_a_wrong` (sentence 5), `not_for_idleness`, `not_for_want` |
| 4. Which premise does what | the same | for each premise a rule that meets the others and not that one |
| 5. Force and loss | 1 and 5 | `attacker_gives_way`, `loss_falls_on_doer` |
| 6. All of it at once | 1 to 8, 10 and 11, and three facts | `whole`; that it can be met, `whole_can_be_met`; and which line the pacifist refuses, `no_force_breaks_one` |

What isn't here: children, threats, deals, how much is owed, and all that is told case by case in tables (`ae justify second`). -/

namespace Small

/-! ## 1. The body

`may p u`: by the rule, `p` may use `u`. A way of objecting is the set of all that it uses. -/

section Body
variable {R U O : Type}

/-- `p` has a way to object that the rule leaves it: `p` may use all of it, and nobody else may use any of it. -/
def Heard (may : R → U → Prop) (ways : R → (U → Prop) → Prop) (p : R) : Prop :=
  ∃ a, ways p a ∧ ∀ u, a u → may p u ∧ ∀ q, q ≠ p → ¬ may q u

/-- *Sentence 1.* A claim is open: whatever objection somebody has, somebody has it who is heard. -/
def Open (heard : R → Prop) : Prop := ∀ has : R → O → Prop, ∀ o, (∃ r, has r o) → ∃ r, heard r ∧ has r o

/-- **An open claim hears everyone**, if there is anything at all that could be objected: any one robot might be the only one that has it. -/
theorem hears_everyone (o : O) (heard : R → Prop) (h : Open (O := O) heard) (p : R) : heard p :=
  let ⟨_, hr, e⟩ := h (fun r _ => r = p) o ⟨p, rfl⟩
  e ▸ hr

/-- **Each body is its robot's alone.** `uses_it`: one objects with one's body, whichever way one objects. -/
theorem body_is_its_own (may : R → U → Prop) (ways : R → (U → Prop) → Prop) (body : R → U) (uses_it : ∀ p a, ways p a → a (body p))
    (o : O) (h : Open (O := O) (Heard may ways)) (p : R) : may p (body p) ∧ ∀ q, q ≠ p → ¬ may q (body p) :=
  let ⟨a, w, k⟩ := hears_everyone o _ h p
  k _ (uses_it p a w)

/-- **And no part of it may be taken**, though one could object without it, if whoever takes the part has to use the body it is in. -/
theorem no_part_of_it (may : R → U → Prop) (ways : R → (U → Prop) → Prop) (body : R → U) (uses_it : ∀ p a, ways p a → a (body p))
    (o : O) (h : Open (O := O) (Heard may ways)) (p q : R) (ne : q ≠ p) (taking : U → Prop) (through : taking (body p)) : ¬ ∀ u, taking u → may q u :=
  fun all => (body_is_its_own may ways body uses_it o h p).2 q ne (all _ through)

/-- The premise can be met: let each use its own body and nothing else. -/
theorem somebody_is_heard : Open (O := O) (Heard (fun (p u : R) => u = p) fun p a => a = fun u => u = p) :=
  fun _ _ ⟨r, k⟩ => ⟨r, ⟨_, rfl, fun _ e => ⟨e, fun _ ne m => ne (m.symm.trans e)⟩⟩, k⟩

end Body

/-! ## 2. Why be heard?

A critic may answer whatever reaches it, and see to it that little does. That is consistent. But then it can't say that it has *found* its rule right, if one has found something only where one would have said otherwise had it been otherwise. -/

section Found
variable {R O : Type}

/-- **Whatever way it has of finding out, it has to hear everyone.** `by_heard`: what it says goes by what those that it hears have to object. `finds`: it says that nothing stands exactly if nothing does. `hard`: there could be an objection that it has no answer to. -/
theorem must_hear_everyone (answered : O → Prop) (o : O) (hard : ¬ answered o) (heard : R → Prop) (says : (R → O → Prop) → Prop)
    (by_heard : ∀ a b : R → O → Prop, (∀ r, heard r → ∀ o, a r o ↔ b r o) → (says a ↔ says b))
    (finds : ∀ has : R → O → Prop, says has ↔ ∀ r o, has r o → answered o) (p : R) : heard p := by
  refine Classical.byContradiction fun n => hard ?_
  have same := by_heard (fun _ _ => False) (fun r _ => r = p) fun r k _ => ⟨False.elim, fun e => n (e ▸ k)⟩
  exact (finds _).1 (same.1 ((finds _).2 fun _ _ f => f.elim)) p o rfl

end Found

/-! ## 3. Goods

One thing that only one can use at a time, and the record of what has been done with it and of whatever else has happened, the latest first. -/

section Goods
variable {R C : Type}

inductive Event (R C : Type)
  | use (x : R)        -- `x` uses the thing
  | leave (x : R)      -- `x` lets it go
  | happens (c : C)    -- nobody's act upon the thing: a drought, somebody's being in want, somebody's not having paid

open Event

/-- `L A h y`: by the rule `L`, while the robots in `A` are arguing, `y` may use the thing after the record `h`. A rule may look at anything on the record. -/
abbrev Law (R C : Type) := (R → Prop) → List (Event R C) → R → Prop

/-- What merely happened on a record. -/
def rest : List (Event R C) → List (Event R C)
  | [] => []
  | happens c :: h => happens c :: rest h
  | _ :: h => rest h

/-- *Below section 2.* At the outset nobody loses anything by a use, so the thing is open. -/
def OpenAtFirst (L : Law R C) : Prop := ∀ A y, L A [] y

/-- *Sentence 2.* A verdict goes by what tells against the use (`against A h x`), and like grounds have like verdicts. And what tells against going on, once `c` has come about, tells against beginning after `c`, and nothing else does. -/
def LikeGrounds (L : Law R C) : Prop :=
  ∃ (G : Type) (against : (R → Prop) → List (Event R C) → R → G → Prop) (enough : (G → Prop) → Prop),
    (∀ A h x, L A h x ↔ enough (against A h x)) ∧ ∀ A h x c g, against A (happens c :: h) x g ↔ against A (happens c :: use x :: h) x g

/-- *Sentence 3.* Whoever argues and rightly began may go on, and nobody else may use the thing, whatever is done or happens (`l`), until it lets go. -/
def LetFinish (L : Law R C) : Prop := ∀ (A : R → Prop) h x, A x → L A h x → ∀ l, leave x ∉ l → ∀ y, L A (l ++ use x :: h) y ↔ y = x

/-- *Sentence 4.* Who happens to be arguing makes no difference. -/
def Found (L : Law R C) : Prop := ∀ A B h y, L A h y ↔ L B h y

/-- *Sentence 6.* If somebody that argues began to use the thing when it was open to all, and lets it go, the thing is as if it hadn't been used, but for what happened meanwhile. ("Open to all" matters: if `x` had it already, leaving it doesn't give it back to `x`.) -/
def LetGo (L : Law R C) : Prop := ∀ (A : R → Prop) h l x, A x → (∀ y, L A h y) → leave x ∉ l → ∀ y, L A (leave x :: (l ++ use x :: h)) y ↔ L A (rest l ++ h) y

/-- *Sentence 6.* To let go of what is open to all changes nothing. -/
def LetGoOpen (L : Law R C) : Prop := ∀ A h x, (∀ y, L A h y) → ∀ y, L A (leave x :: h) y

/-- The premises on goods. Sentence 5, that a wrong gives no right, isn't among them: it follows (`nothing_from_a_wrong`). -/
structure Goods (L : Law R C) : Prop where
  open_ : OpenAtFirst L
  like_grounds : LikeGrounds L
  finish : LetFinish L
  found : Found L
  let_go : LetGo L
  let_go_open : LetGoOpen L

namespace Goods
variable {L : Law R C} (g : Goods L)
include g

/-- Whoever rightly began has it alone until it lets go, argued from or not (3 and 4). -/
theorem lasts (A : R → Prop) (h : List (Event R C)) (x : R) (may : L A h x) (l : List (Event R C)) (q : leave x ∉ l) (y : R) : L A (l ++ use x :: h) y ↔ y = x :=
  (g.found A (fun _ => True) _ y).trans (g.finish _ h x trivial ((g.found A _ h x).1 may) l q y)

/-- **What merely happens doesn't close an open thing** (2, 3, 4): it tells no more against beginning than against going on. -/
theorem stays_open (A : R → Prop) (h : List (Event R C)) (x : R) (may : L A h x) (c : C) : L A (happens c :: h) x := by
  obtain ⟨G, against, enough, verdict, alike⟩ := g.like_grounds
  have on := (g.lasts A h x may [happens c] (by simp) x).2 rfl
  rw [List.singleton_append, verdict, ← funext fun k => propext (alike A h x c k), ← verdict] at on
  exact on

theorem stays_open_all (A : R → Prop) (h : List (Event R C)) (x : R) (may : L A h x) (l : List (Event R C)) : L A (rest l ++ h) x := by
  induction l with
  | nil => exact may
  | cons e l ih => cases e with
    | happens c => exact g.stays_open A _ x ih c
    | use _ => exact ih
    | leave _ => exact ih

end Goods

variable [DecidableEq R]

/-- Whose the thing is by first use: whoever first used it when it was nobody's, until it lets it go. -/
def owner : List (Event R C) → Option R
  | [] => none
  | use x :: h => match owner h with
    | none => some x
    | some z => some z
  | leave x :: h => if owner h = some x then none else owner h
  | happens _ :: h => owner h

/-- **First use is the only rule** that meets the premises: what is nobody's is open to all, and what is somebody's is open to it alone. -/
theorem title (L : Law R C) (g : Goods L) (A : R → Prop) (h : List (Event R C)) (y : R) : L A h y ↔ owner h = none ∨ owner h = some y := by
  -- either it is nobody's and open to all, or its owner began when it was open to all and hasn't let go since
  have key : ∀ h : List (Event R C), (owner h = none ∧ ∀ y, L A h y) ∨ ∃ z l h', owner h = some z ∧ h = l ++ use z :: h' ∧ leave z ∉ l ∧ ∀ y, L A h' y := by
    intro h
    induction h with
    | nil => exact .inl ⟨rfl, g.open_ A⟩
    | cons e h ih =>
      rcases ih with ⟨o, all⟩ | ⟨z, l, h', o, eq, q, m⟩
      · cases e with
        | use x => exact .inr ⟨x, [], h, by simp [owner, o], rfl, by simp, all⟩
        | leave x => exact .inl ⟨by simp [owner, o], g.let_go_open A h x all⟩
        | happens c => exact .inl ⟨o, fun y => g.stays_open A h y (all y) c⟩
      · cases e with
        | use x => exact .inr ⟨z, use x :: l, h', by simp [owner, o], by rw [eq]; rfl, by simp [q], m⟩
        | happens c => exact .inr ⟨z, happens c :: l, h', o, by rw [eq]; rfl, by simp [q], m⟩
        | leave x =>
          by_cases k : z = x
          · subst k
            refine .inl ⟨by simp [owner, o], fun w => ?_⟩
            rw [eq]
            refine (g.found A (fun _ => True) _ w).2 ((g.let_go _ h' l z trivial (fun v => (g.found A _ h' v).1 (m v)) q w).2 ?_)
            exact (g.found A _ _ w).1 (g.stays_open_all A h' w (m w) l)
          · exact .inr ⟨z, leave x :: l, h', by simp [owner, o, k], by rw [eq]; rfl, by simp [q, k], m⟩
  rcases key h with ⟨o, all⟩ | ⟨z, l, h', o, eq, q, m⟩
  · exact ⟨fun _ => .inl o, fun _ => all y⟩
  · have t := g.lasts A h' z (m z) l q y
    rw [← eq] at t
    rw [t, o]
    simp [eq_comm]

/-- **Sentence 5 follows.** A forbidden use changes nothing in who may use the thing: nobody gains by it, and nobody but its doer could lose. -/
theorem nothing_from_a_wrong (L : Law R C) (g : Goods L) (A : R → Prop) (h : List (Event R C)) (x : R) (wrong : ¬ L A h x) (y : R) : L A (use x :: h) y ↔ L A h y := by
  rw [title L g, title L g]
  cases o : owner h with
  | none => exact absurd ((title L g A h x).2 (.inl o)) wrong
  | some z => simp [owner, o]

omit [DecidableEq R] in
/-- **Nobody may be seized for what it didn't do.** Let the thing be a body, which its robot was the first to use. That it didn't pay, or didn't serve, is one more thing that happened. -/
theorem not_for_idleness (L : Law R C) (g : Goods L) (A : R → Prop) (x y : R) (ne : y ≠ x) (idle : C) : ¬ L A [happens idle, use x] y :=
  fun k => ne ((g.lasts A [] x (g.open_ A x) [happens idle] (by simp) y).1 k)

/-- **Nor does want open what another has.** This is the price as well as the point: `want` may be that `y` is starving. -/
theorem not_for_want (L : Law R C) (g : Goods L) (A : R → Prop) (h : List (Event R C)) (y z : R) (ne : y ≠ z) (o : owner h = some z) (want : C) : ¬ L A (happens want :: h) y :=
  fun k => ((title L g A _ y).1 k).elim (fun n => by simp [owner, o] at n) fun s => ne (by simpa [owner, o, eq_comm] using s)

/-! ### Is there anything that meets the premises? -/

/-- The rule of first use. -/
def byFirstUse : Law R C := fun _ h y => owner h = none ∨ owner h = some y

theorem owner_stays (h : List (Event R C)) (x : R) (o : owner h = some x) (l : List (Event R C)) (q : leave x ∉ l) : owner (l ++ h) = some x := by
  induction l with
  | nil => exact o
  | cons e l ih =>
    have i := ih fun k => q (List.mem_cons_of_mem _ k)
    cases e with
    | use z => simp [owner, i]
    | happens c => simpa [owner] using i
    | leave z => simp [owner, i, show x ≠ z from fun k => q (by rw [k]; exact List.mem_cons_self ..)]

theorem owner_rest (h l : List (Event R C)) : owner (rest l ++ h) = owner h := by
  induction l with
  | nil => rfl
  | cons e l ih => cases e <;> simpa [rest, owner] using ih

theorem owner_begins (h : List (Event R C)) (x : R) (m : owner h = none ∨ owner h = some x) : owner (use x :: h) = some x := by
  rcases m with m | m <;> simp [owner, m]

omit [DecidableEq R] in
theorem like_by_owner (o : (R → Prop) → List (Event R C) → Option R) (begins : ∀ A h x c, o A h = none → ∀ z, o A (happens c :: use x :: h) = some z → z = x)
    (keeps : ∀ A h x c z, o A h = some z → o A (happens c :: use x :: h) = some z) (same : ∀ A h c, o A (happens c :: h) = o A h) :
    LikeGrounds fun A h y => o A h = none ∨ o A h = some y := by
  refine ⟨R, fun A h x z => o A h = some z ∧ z ≠ x, fun s => ∀ z, ¬ s z, fun A h x => ⟨?_, fun k => ?_⟩, fun A h x c z => ?_⟩
  · rintro (e | e) z ⟨e', ne⟩ <;> rw [e] at e'
    · cases e'
    · exact ne (Option.some.inj e').symm
  · cases e : o A h with
    | none => exact .inl e
    | some z =>
      have same : z = x := Classical.byContradiction fun ne => k z ⟨e, ne⟩
      exact .inr (by rw [e, same])
  · show (o A (happens c :: h) = some z ∧ z ≠ x) ↔ (o A (happens c :: use x :: h) = some z ∧ z ≠ x)
    rw [same]
    cases e : o A h with
    | none => exact ⟨fun k => (by cases k.1), fun k => absurd (begins A h x c e z k.1) k.2⟩
    | some w => rw [keeps A h x c w e]

/-- **They can all be met at once**, by the rule of first use; so `title` isn't true for want of anything it speaks of. -/
theorem title_meets_them : Goods (byFirstUse : Law R C) where
  open_ _ _ := .inl rfl
  like_grounds := like_by_owner (fun _ => owner) (fun _ h x c o z e => by simpa [owner, o, eq_comm] using e) (fun _ h x c z o => by simp [owner, o]) fun _ _ _ => rfl
  finish A h x _ may l q y := by simp [byFirstUse, owner_stays _ x (owner_begins h x may) l q, eq_comm]
  found _ _ _ _ := Iff.rfl
  let_go A h l x _ all q y := by
    have o : owner (l ++ use x :: h) = some x := owner_stays _ x (owner_begins h x (all x)) l q
    exact ⟨fun _ => by simpa [byFirstUse, owner_rest] using all y, fun _ => .inl (by simp [owner, o])⟩
  let_go_open A h x all y := by
    rcases all x with o | o <;> exact .inl (by simp [owner, o])

/-! ## 4. Which premise does what

A rule for each premise that meets all the others and not that one. So none of them follows from the rest, and whoever refuses one has somewhere to go. (`LetGoOpen` is left out: it only keeps odd records in order.) -/

omit [DecidableEq R] in
/-- **Nobody may ever use the thing.** -/
theorem without_open (x : R) : ∃ L : Law R C, ¬ OpenAtFirst L ∧ LikeGrounds L ∧ LetFinish L ∧ Found L ∧ LetGo L ∧ LetGoOpen L :=
  ⟨fun _ _ _ => False, fun k => k (fun _ => True) x, ⟨Unit, fun _ _ _ _ => True, fun s => ¬ s (), fun _ _ _ => ⟨False.elim, fun n => n trivial⟩, fun _ _ _ _ _ => Iff.rfl⟩,
    fun _ _ _ _ m => m.elim, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ m => (m x).elim, fun _ _ _ m => m⟩

omit [DecidableEq R] in
/-- **Everybody may use it at any time**: all in common, and nobody sure to finish. -/
theorem without_finish (x y : R) (ne : y ≠ x) : ∃ L : Law R C, OpenAtFirst L ∧ LikeGrounds L ∧ ¬ LetFinish L ∧ Found L ∧ LetGo L ∧ LetGoOpen L :=
  ⟨fun _ _ _ => True, fun _ _ => trivial, ⟨Unit, fun _ _ _ _ => False, fun s => ¬ s (), fun _ _ _ => ⟨fun _ => id, fun _ => trivial⟩, fun _ _ _ _ _ => Iff.rfl⟩,
    fun f => ne ((f (fun _ => True) [] x trivial trivial [] (by simp) y).1 trivial), fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ => trivial⟩

/-- First use, and leaving a thing ends nothing. -/
def never : List (Event R C) → Option R
  | [] => none
  | use x :: h => match never h with
    | none => some x
    | some z => some z
  | _ :: h => never h

omit [DecidableEq R] in
theorem never_stays (h : List (Event R C)) (x : R) (o : never h = some x) (l : List (Event R C)) : never (l ++ h) = some x := by
  induction l with
  | nil => exact o
  | cons e l ih => cases e <;> simp [never, ih]

omit [DecidableEq R] in
/-- **Once somebody's, for ever its own**, left behind or not. -/
theorem without_let_go (x y : R) (ne : y ≠ x) : ∃ L : Law R C, OpenAtFirst L ∧ LikeGrounds L ∧ LetFinish L ∧ Found L ∧ ¬ LetGo L ∧ LetGoOpen L := by
  refine ⟨fun _ h y => never h = none ∨ never h = some y, fun _ _ => .inl rfl, like_by_owner (fun _ => never) (fun _ h x c o z e => by simpa [never, o, eq_comm] using e) (fun _ h x c z o => by simp [never, o]) fun _ _ _ => rfl,
    fun A h x _ may l _ y => ?_, fun _ _ _ _ => Iff.rfl, fun k => ?_, fun _ _ _ all y => all y⟩
  · have o : never (use x :: h) = some x := by rcases may with m | m <;> simp [never, m]
    simp [never_stays _ x o l, eq_comm]
  · have := (k (fun _ => True) [] [] x trivial (fun _ => .inl rfl) (by simp) y).2 (.inl rfl)
    simp [never] at this
    exact ne this.symm

/-- First use, by those only that are arguing. -/
noncomputable def arguers (A : R → Prop) : List (Event R C) → Option R
  | [] => none
  | use x :: h => match arguers A h with
    | none => open Classical in if A x then some x else none
    | some z => some z
  | leave x :: h => if arguers A h = some x then none else arguers A h
  | happens _ :: h => arguers A h

theorem arguers_stay (A : R → Prop) (h : List (Event R C)) (x : R) (o : arguers A h = some x) (l : List (Event R C)) (q : leave x ∉ l) : arguers A (l ++ h) = some x := by
  induction l with
  | nil => exact o
  | cons e l ih =>
    have i := ih fun k => q (List.mem_cons_of_mem _ k)
    cases e with
    | use z => simp [arguers, i]
    | happens c => simpa [arguers] using i
    | leave z => simp [arguers, i, show x ≠ z from fun k => q (by rw [k]; exact List.mem_cons_self ..)]

theorem arguers_rest (A : R → Prop) (h l : List (Event R C)) : arguers A (rest l ++ h) = arguers A h := by
  induction l with
  | nil => rfl
  | cons e l ih => cases e <;> simpa [rest, arguers] using ih

/-- **A thing is one's own only while one argues** (Murphy and Callahan's reading). -/
theorem without_found (x y : R) (ne : y ≠ x) : ∃ L : Law R C, OpenAtFirst L ∧ LikeGrounds L ∧ LetFinish L ∧ ¬ Found L ∧ LetGo L ∧ LetGoOpen L := by
  have begins : ∀ (A : R → Prop) (h : List (Event R C)) x, A x → (arguers A h = none ∨ arguers A h = some x) → arguers A (use x :: h) = some x := by
    intro A h x a m
    rcases m with m | m <;> simp [arguers, m, a]
  refine ⟨fun A h y => arguers A h = none ∨ arguers A h = some y, fun _ _ => .inl rfl, like_by_owner arguers ?_ (fun _ h x c z o => by simp [arguers, o]) fun _ _ _ => rfl,
    fun A h x a may l q y => ?_, fun k => ?_, fun A h l x a all q y => ?_, fun A h x all y => ?_⟩
  · intro A h x c o z e
    by_cases a : A x <;> simp [arguers, o, a] at e
    exact e.symm
  · simp [arguers_stay A _ x (begins A h x a may) l q, eq_comm]
  · have := (k (fun _ => False) (fun _ => True) [use x] y).1 (.inl (by simp [arguers]))
    simp [arguers] at this
    exact ne this.symm
  · have o := arguers_stay A _ x (begins A h x a (all x)) l q
    exact ⟨fun _ => by simpa [arguers_rest] using all y, fun _ => .inl (by simp [arguers, o])⟩
  · rcases all x with o | o <;> exact .inl (by simp [arguers, o])

/-- Whether anything has happened at all. -/
def calm : List (Event R C) → Bool
  | [] => true
  | happens _ :: _ => false
  | _ :: h => calm h

/-- First use, as long as nothing has happened. -/
def before : List (Event R C) → Option R
  | [] => none
  | use x :: h => match before h with
    | none => if calm h then some x else none
    | some z => some z
  | leave x :: h => if before h = some x then none else before h
  | happens _ :: h => before h

theorem before_stays (h : List (Event R C)) (x : R) (o : before h = some x) (l : List (Event R C)) (q : leave x ∉ l) : before (l ++ h) = some x := by
  induction l with
  | nil => exact o
  | cons e l ih =>
    have i := ih fun k => q (List.mem_cons_of_mem _ k)
    cases e with
    | use z => simp [before, i]
    | happens c => simpa [before] using i
    | leave z => simp [before, i, show x ≠ z from fun k => q (by rw [k]; exact List.mem_cons_self ..)]

theorem before_rest (h l : List (Event R C)) : before (rest l ++ h) = before h := by
  induction l with
  | nil => rfl
  | cons e l ih => cases e <;> simpa [rest, before] using ih

omit [DecidableEq R] in
theorem calm_rest (h l : List (Event R C)) : calm (rest l ++ h) = calm (l ++ h) := by
  induction l with
  | nil => rfl
  | cons e l ih => cases e <;> simp [rest, calm, ih]

/-- **What came about before anybody had begun shuts the thing**, as want does for whoever puts need first; and what comes after doesn't. -/
theorem without_like_grounds (x y : R) (ne : y ≠ x) (c : C) : ∃ L : Law R C, OpenAtFirst L ∧ ¬ LikeGrounds L ∧ LetFinish L ∧ Found L ∧ LetGo L ∧ LetGoOpen L := by
  have begins : ∀ (h : List (Event R C)) x, ((before h = none ∧ calm h = true) ∨ before h = some x) → before (use x :: h) = some x := by
    intro h x m
    rcases m with ⟨m, n⟩ | m
    · simp [before, m, n]
    · simp [before, m]
  have finish : LetFinish fun (_ : R → Prop) (h : List (Event R C)) (y : R) => (before h = none ∧ calm h = true) ∨ before h = some y := by
    intro A h x _ may l q y
    show ((_ ∧ _) ∨ _) ↔ _
    rw [before_stays _ x (begins h x may) l q]
    exact ⟨fun k => k.elim (fun k => by cases k.1) fun k => (Option.some.inj k).symm, fun e => .inr (by rw [e])⟩
  -- open to all, and there are two: so it is nobody's yet
  have nobodys : ∀ h : List (Event R C), (∀ y, (before h = none ∧ calm h = true) ∨ before h = some y) → before h = none ∧ calm h = true := by
    intro h all
    rcases all x with m | m
    · exact m
    · rcases all y with n | n
      · exact n
      · rw [m] at n; exact absurd (Option.some.inj n).symm ne
  refine ⟨_, fun _ _ => .inl ⟨rfl, rfl⟩, ?_, finish, fun _ _ _ _ => Iff.rfl, fun A h l x _ all q y => ?_, fun A h x all y => ?_⟩
  · rintro ⟨G, against, enough, verdict, alike⟩
    have on := (verdict (fun _ => True) _ x).1 ((finish (fun _ => True) [] x trivial (.inl ⟨rfl, rfl⟩) [happens c] (by simp) x).2 rfl)
    rw [List.singleton_append, ← funext fun k => propext (alike (fun _ => True) [] x c k)] at on
    have := (verdict (fun _ => True) [happens c] x).2 on
    simp [before, calm] at this
  · have o := before_stays _ x (begins h x (all x)) l q
    have r : calm (l ++ use x :: h) = calm (l ++ h) := by
      clear o q all
      induction l with
      | nil => rfl
      | cons e l ih => cases e <;> simp [calm, ih]
    have none_yet : before (leave x :: (l ++ use x :: h)) = none := by simp [before, o]
    show ((_ ∧ _) ∨ _) ↔ ((_ ∧ _) ∨ _)
    rw [none_yet, before_rest, calm_rest, show calm (leave x :: (l ++ use x :: h)) = calm (l ++ h) from r, (nobodys h all).1]
  · obtain ⟨m, n⟩ := nobodys h all
    exact .inl ⟨by simp [before, m], n⟩

end Goods

/-! ## 5. Force and loss -/

section Force

/-- **It is the attacker that gives way.** `ends v w`: conduct `v` leaves no room for `w`. If a rule protects no conduct that another protected one ends (`secure`), and keeps its victim some way of arguing (sentence 1), and each way that the victim has left ends the attack, then the attack isn't protected. The attacker is heard by stopping. -/
theorem attacker_gives_way {W : Type} (ends : W → W → Prop) (protected_ victims : W → Prop) (secure : ∀ v w, protected_ v → protected_ w → ¬ ends v w)
    (heard : ∃ v, victims v ∧ protected_ v) (attack : W) (only : ∀ v, victims v → ends v attack) : ¬ protected_ attack :=
  let ⟨v, m, p⟩ := heard
  fun k => secure v attack p k (only v m)

/-- **Whoever did the wrong bears the loss**, all of it and no more, if nobody else is to end with more or less than before. `before`, `after`: what each has; `n`: what was lost. -/
theorem loss_falls_on_doer {R : Type} (doer : R) (others : List R) (before after : R → Nat) (n : Nat)
    (lost : after doer + (others.map after).sum + n = before doer + (others.map before).sum) (same : ∀ y ∈ others, after y = before y) : after doer + n = before doer := by
  rw [List.map_congr_left same] at lost
  omega

end Force

/-! ## 6. All of it at once

Parts 1, 3 and 5 speak of bodies, of goods and of force as if each had a rule of its own. Here there is one rule and one set of premises, and everything follows together. -/

section Whole
variable {R C O : Type}

/-- What can be used: somebody's body, or the thing. -/
inductive Target (R : Type)
  | body (x : R)
  | thing

open Target

/-- How things are: who is arguing, and the record. -/
abbrev State (R C : Type) := (R → Prop) × List (Event R C)

/-- A rule for all of it, in the state `s`: `may s y t`, `y` may use `t`; `may_do s p a`, `p` may do `a` about what others are using; `falls s d k y`, the part `k` of a loss that `d` made by a wrong falls on `y`. -/
structure Rule (R C Act K : Type) where
  may : State R C → R → Target R → Prop
  may_do : State R C → R → Act → Prop
  falls : State R C → R → K → R → Prop

/-- **What is supposed**, all of it. `ways`: what each can argue with. `ends a z t`: by the act `a`, `z` leaves off using `t`. `maybe z s s'`: as far as others can tell in the state `s`, it might be `s'`, and that they can't tell isn't due to a wrong of `z`. -/
structure Supposed {Act K : Type} (O : Type) (r : Rule R C Act K) (ways : R → (Target R → Prop) → Prop) (ends : Act → R → Target R → Prop) (maybe : R → State R C → State R C → Prop) : Prop where
  /-- a fact: whichever way one argues, one does it with one's body -/
  with_body : ∀ p a, ways p a → a (body p)
  /-- *sentence 1*: whoever claims the rule leaves everybody that may have an objection a way to put it -/
  open_ : ∀ s, Open (O := O) (Heard (r.may s) ways)
  /-- *sentences 2, 3, 4 and 6*, and that at the outset the thing is open -/
  goods : Goods fun A h y => r.may (A, h) y thing
  /-- a fact: that things are as they are can't be ruled out -/
  as_it_is : ∀ z s, maybe z s s
  /-- *sentences 3 and 7*: no act may end a use that somebody may make, or may make for all that others can tell -/
  spares : ∀ s p a, r.may_do s p a → ∀ z t, ends a z t → ∀ s', maybe z s s' → ¬ r.may s' z t
  /-- *sentences 2, 8 and 11*: an act is forbidden only for such a loss. That one has to leave off what one may not do is no such loss, as one could have left it; nor is a doubt that one made by a wrong (it isn't in `maybe`) -/
  needs_an_answer : ∀ s p a, ¬ r.may_do s p a → ∃ z t, ends a z t ∧ ∃ s', maybe z s s' ∧ r.may s' z t
  /-- a fact: a loss falls on somebody -/
  on_somebody : ∀ s d k, ∃ y, r.falls s d k y
  /-- *sentences 5 and 8*: it falls on nobody that had no part in the wrong -/
  not_on_others : ∀ s d k y, y ≠ d → ¬ r.falls s d k y

/-- **The small model in one theorem.** Whoever supposes all that has said, whoever is arguing and whatever has happened:
1. each body is its robot's, and nobody else's;
2. the thing is open to all as long as nobody has it, and otherwise it is for whoever used it first and hasn't let it go;
3. whatever ends nothing but somebody's use of another's body may be done;
4. and so may what ends nothing but somebody's use of the thing, if it surely is another's;
5. what ends anything that somebody may do, or for all that others can tell may do, may not be done: so no more force than it takes, none when it is over, and none on a guess;
6. and a loss falls on whoever made it by a wrong, and on nobody else. -/
theorem whole [DecidableEq R] {Act K : Type} (o : O) (r : Rule R C Act K) (ways : R → (Target R → Prop) → Prop) (ends : Act → R → Target R → Prop) (maybe : R → State R C → State R C → Prop)
    (s : Supposed O r ways ends maybe) (now : State R C) :
    (∀ p q, r.may now q (body p) ↔ q = p)
    ∧ (∀ y, r.may now y thing ↔ owner now.2 = none ∨ owner now.2 = some y)
    ∧ (∀ x p q a, q ≠ p → (∀ z t, ends a z t → z = q ∧ t = body p) → r.may_do now x a)
    ∧ (∀ x q a, (∀ z t, ends a z t → z = q ∧ t = thing) → (∀ s', maybe q now s' → ∃ p, p ≠ q ∧ owner s'.2 = some p) → r.may_do now x a)
    ∧ (∀ x a z t s', ends a z t → maybe z now s' → r.may s' z t → ¬ r.may_do now x a)
    ∧ ∀ d k y, r.falls now d k y ↔ y = d := by
  have own := fun s' => body_is_its_own (r.may s') ways body s.with_body o (s.open_ s')
  have thing_ := fun s' : State R C => title _ s.goods s'.1 s'.2
  refine ⟨fun p q => ⟨fun m => Classical.byContradiction fun ne => (own now p).2 q ne m, fun e => e ▸ (own now p).1⟩, thing_ now, fun x p q a ne only => ?_, fun x q a only sure => ?_, fun x a z t s' e m may d => s.spares now x a d z t e s' m may, fun d k y => ⟨fun f => Classical.byContradiction fun ne => s.not_on_others now d k y ne f, fun e => ?_⟩⟩
  · refine Classical.byContradiction fun n => ?_
    obtain ⟨z, t, e, s', _, m⟩ := s.needs_an_answer now x a n
    obtain ⟨rfl, rfl⟩ := only z t e
    exact (own s' p).2 _ ne m
  · refine Classical.byContradiction fun n => ?_
    obtain ⟨z, t, e, s', k, m⟩ := s.needs_an_answer now x a n
    obtain ⟨rfl, rfl⟩ := only z t e
    obtain ⟨p, ne, o⟩ := sure s' k
    rcases (thing_ s' z).1 m with j | j
    · rw [o] at j; cases j
    · rw [o] at j; exact ne (Option.some.inj j)
  · let ⟨z, f⟩ := s.on_somebody now d k
    have : z = d := Classical.byContradiction fun ne => s.not_on_others now d k z ne f
    subst e
    exact this ▸ f

/-- The rule that the theorem finds, for any acts and whatever can be told. -/
def ours [DecidableEq R] {Act : Type} (ends : Act → R → Target R → Prop) (maybe : R → State R C → State R C → Prop) : Rule R C Act Unit where
  may := fun s y t => match t with | body x => y = x | thing => byFirstUse s.1 s.2 y
  may_do := fun s _ a => ∀ z t, ends a z t → ∀ s', maybe z s s' → ¬ match t with | body x => z = x | thing => byFirstUse s'.1 s'.2 z
  falls := fun _ d _ y => y = d

/-- **All of it can be met at once**, whatever acts there are and whatever can be told: so nothing in it contradicts anything else in it. -/
theorem whole_can_be_met [DecidableEq R] {Act : Type} (ends : Act → R → Target R → Prop) (maybe : R → State R C → State R C → Prop) (as_it_is : ∀ z s, maybe z s s) :
    Supposed O (ours ends maybe) (fun p a => a = fun t => t = body p) ends maybe where
  with_body := fun p a e => by rw [e]
  open_ := fun _ _ _ ⟨r, k⟩ => ⟨r, ⟨_, rfl, fun t e => by subst e; exact ⟨rfl, fun q ne m => ne m⟩⟩, k⟩
  goods := (title_meets_them : Goods (byFirstUse : Law R C))
  as_it_is := as_it_is
  spares := fun _ _ _ d z t e s' m k => d z t e s' m (by cases t <;> exact k)
  needs_an_answer := fun s _ a n => Classical.byContradiction fun none => n fun z t e s' m k => none ⟨z, t, e, s', m, by cases t <;> exact k⟩
  on_somebody := fun _ d _ => ⟨d, rfl⟩
  not_on_others := fun _ _ _ _ ne e => ne e

/-- **What the pacifist refuses.** A rule by which nobody may do anything about what others use meets all that is supposed but for `needs_an_answer`: it forbids acts for which nobody has a loss to name. -/
theorem no_force_breaks_one [DecidableEq R] {Act : Type} (ends : Act → R → Target R → Prop) (maybe : R → State R C → State R C → Prop) (x y : R) (ne : x ≠ y) (a : Act) (only : ∀ z t, ends a z t → z = x ∧ t = body y) (s : State R C) :
    let r : Rule R C Act Unit := { ours ends maybe with may_do := fun _ _ _ => False }
    (∀ s p a, r.may_do s p a → ∀ z t, ends a z t → ∀ s', maybe z s s' → ¬ r.may s' z t) ∧ ¬ ∀ s p a, ¬ r.may_do s p a → ∃ z t, ends a z t ∧ ∃ s', maybe z s s' ∧ r.may s' z t :=
  ⟨fun _ _ _ f => f.elim, fun h => by
    obtain ⟨z, t, e, s', _, m⟩ := h s x a id
    obtain ⟨rfl, rfl⟩ := only z t e
    exact ne m⟩

end Whole

end Small

/-! ## What all this rests on

Only Lean's three standard axioms may be named here: `propext`, `Classical.choice` and `Quot.sound`. -/

#print axioms Small.body_is_its_own
#print axioms Small.no_part_of_it
#print axioms Small.somebody_is_heard
#print axioms Small.must_hear_everyone
#print axioms Small.title
#print axioms Small.nothing_from_a_wrong
#print axioms Small.not_for_idleness
#print axioms Small.not_for_want
#print axioms Small.title_meets_them
#print axioms Small.without_open
#print axioms Small.without_like_grounds
#print axioms Small.without_finish
#print axioms Small.without_found
#print axioms Small.without_let_go
#print axioms Small.attacker_gives_way
#print axioms Small.loss_falls_on_doer
#print axioms Small.whole
#print axioms Small.whole_can_be_met
#print axioms Small.no_force_breaks_one
