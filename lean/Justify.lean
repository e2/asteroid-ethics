/-!
# The closed form of answerability, for goods (../docs/justification.md §5)

The justification model of `rust/src/justify.rs`, for goods, at every horizon, for any number of robots
and of goods. A history records who holds each good in each round, newest round first; before the first
round nobody holds anything.

A dialogue of robot `x` stands on some of the goods `x` holds where it begins. It presupposes that no
one else may use them until `x` lets them go, so it conflicts with a dialogue of another robot, begun
later and standing on one of the same goods, while it is still in force. Under answerability, conflicts
go to the earlier dialogue, and the dialogues that could have been begun count, so a robot may stand on
any of the goods it holds. A dialogue counts if no earlier counted dialogue conflicts with it.

Proved here, with no premise beyond these definitions:
* `title_unique`: `r` is the only ownership rule meeting three principles of control (nobody entitled before
  the first round; an unclaimed good passes to whoever takes control of it; title persists until release),
  and each is needed (`title_needs_p0`, `title_needs_p1`, `title_needs_p2`). With `characterise`, any
  standard that passes the test and starts afresh gives the verdict of that rule (`characterise_title`,
  and for several goods `characteriseS_title`);
* `labelled_agrees`: over labelled events (take-up, release, delivery, seizure), title is `r` of the holder
  sequence that writes a delivery as a release and a take-up, so the encoding loses nothing; and
  `characterise_labelled`: at every event point, any standard that passes the test and starts afresh gives
  labelled title; `characteriseS_labelled` the same for any number of goods, each labelled round encoded as
  a release phase and a take-up phase for every good at once (`encodeS`, `labelled_agrees2`);
* `title_moves_only_by_release`: whatever others do, title moves only by its holder's release (for
  several goods, `title_moves_only_by_releaseS`);
* `counts_iff` (one good) and `countsS_iff` (several): a dialogue counts if and only if its robot is `r`
  for every good it stands on. `r` is who would hold the good without force: a holder keeps a good until
  it releases it, and a good nobody is entitled to passes to whoever takes it up;
* `verdict` and `verdictS`: wherever a good is held, a counted dialogue of `r` in force there stands on
  it, and every counted dialogue in force there that stands on it is one of `r`'s. With exclusive means,
  the verdict there is therefore `r`: AE's possession, and nothing else.

* `passes`: answerability passes the self-application test: proposed at a point where its proposer holds
  the good, its surviving norms give the proposer the good until it lets go;
* `self_ownership`: the same for a body, which its robot controls before the first round and no one ever
  lets go.
* `gift`: a gift is its holder's release and the receiver's take-up at once, after which the receiver is
  entitled.
* `characterise`, `answerability_unique`: among *all* standards (any function from a history to the
  dialogues that count), those that pass the self-application test and start afresh once every counted
  dialogue has lapsed cover each point with `r`'s robot, and answerability is one of them
  (`answerability_axioms`). Neither condition can be dropped (`fresh_start_needed`, `test_needed`).
* `characteriseS`, `answerabilityS_unique`: the same for any number of goods, for standards under which a
  good's verdict may depend on every good's history.
* `openness`, `r4_unique`: R4 derived. Whatever the lapse rule (any predicate, which may depend on pauses or
  anything a round records), if dialogues are in force where they begin and lapse by the time their robot
  lets go (R5), openness (the proposer keeps the good until it lets go) and fresh start give `r`'s verdict:
  answerability's with R4, which meets every condition (`r4_conditions`). Without openness, possession as
  title meets the others (`openness_needed`), and so it does if letting go is read as losing hold instead of
  R5's release (`r5_needed`).

The second part, `AE.Exec`, makes every standard of `rust/src/justify.rs` executable and proves each rival
fails the self-application test on a concrete history and on a history of every length (`rivals_every_length`);
exhaustive checks cover two robots at 1–4 rounds and three at 1–3. It also tests `reliance` (`no_reliance_fails`), and proves the executable answerability (the Rust
algorithm) equal to the closed form on every good track of any length (`exec_counts_iff`), and `AE.ExecN` the
same algorithm for any number of robots (`execN_counts_iff`). `AE.Force` proves that proportionate defence
is the only reading of the waiver that passes the self-application test with degrees of force and is
enforceable, for any scale of force and any number of robots (`window`, `windowN`).
The section Necessity, at the end of `AE`, decides necessity at every length, whatever rule settles ties
(`never_held`, `omission_dilemma`). `ae justify closed` checks that the Rust
enumeration (two robots, one good) agrees with these definitions at 1 to 4 rounds.
-/

namespace AE

set_option linter.unusedSectionVars false

variable {R : Type} [DecidableEq R]

/-- Who holds a good in a round: `none` is nobody, `some x` is robot `x`. -/
abbrev Holder (R : Type) := Option R

/-- The history of one good, newest round first. -/
abbrev Hist (R : Type) := List (Holder R)

/-- Who holds the good at the end of a history (before the first round, nobody). -/
def holder : Hist R → Holder R
  | [] => none
  | g :: _ => g

/-- Who would hold the good without force. Control passes peacefully only from the rightful holder who
still holds it, by releasing it; a good nobody is entitled to passes to whoever takes it up. -/
def r : Hist R → Holder R
  | [] => none
  | g :: h =>
    if g = r h then g
    else if r h = none then g
    else if holder h = r h ∧ g = none then g
    else r h

/-! ### What `r` is: three principles of control

An ownership rule is any function from a history to who is entitled. `r` is the only one meeting three
principles (`title_unique`): nobody is entitled before the first round (P0); a good nobody is entitled to
passes to whoever takes control of it, so title begins with control established by one's own act (P1);
and title persists until its holder releases it (P2, R5's release). Each principle is needed: without P1
nobody is ever entitled (`title_needs_p1`); without P2 title follows current control, possession as title
(`title_needs_p2`); without P0 a robot may be entitled to what it never controlled (`title_needs_p0`). So
the characterisation theorems, which give `r`'s verdict, give the ownership rule these three principles
fix, and the rival verdicts are rules that break one of them. -/

/-- The three principles, for an ownership rule `f`. -/
structure TitleRule (f : Hist R → Holder R) : Prop where
  p0 : f [] = none
  p1 : ∀ g h, f h = none → f (g :: h) = g
  p2 : ∀ g h y, f h = some y → f (g :: h) = if holder h = some y ∧ g = none then none else some y

theorem r_title : TitleRule (R := R) r where
  p0 := rfl
  p1 := by
    intro g h e
    simp only [r, e]
    split <;> simp_all
  p2 := by
    intro g h y e
    simp only [r, e]
    by_cases hg : g = some y
    · subst hg; simp
    · by_cases hh : holder h = some y ∧ g = none
      · obtain ⟨h1, rfl⟩ := hh; simp [h1]
      · simp only [hg, reduceCtorEq, hh, ↓reduceIte]

/-- **`r` is the only ownership rule meeting P0, P1 and P2.** -/
theorem title_unique (f : Hist R → Holder R) (t : TitleRule f) : ∀ h, f h = r h := by
  intro h
  induction h with
  | nil => exact t.p0
  | cons g h ih =>
    cases e : r h with
    | none => rw [t.p1 g h (ih.trans e), r_title.p1 g h e]
    | some y => rw [t.p2 g h y (ih.trans e), r_title.p2 g h y e]

/-- Without P1, the rule under which nobody is ever entitled meets P0 and P2, and differs from `r`. -/
theorem title_needs_p1 (a : R) :
    (none : Holder R) = none ∧
    (∀ (g : Holder R) (h : Hist R) (y : R), (none : Holder R) = some y →
      (none : Holder R) = if holder h = some y ∧ g = none then none else some y) ∧
    r [some a] = some a :=
  ⟨rfl, fun _ _ _ e => (by cases e), (by simp [r])⟩

/-- Without P2, title as current control meets P0 and P1, and differs from `r`: after B takes A's good. -/
theorem title_needs_p2 (a b : R) (hab : a ≠ b) :
    holder (R := R) [] = none ∧ (∀ (g : Holder R) h, holder h = none → holder (g :: h) = g) ∧
    holder [some b, some a] = some b ∧ r [some b, some a] = some a := by
  refine ⟨rfl, fun _ _ _ => rfl, rfl, ?_⟩
  have hba : (some b : Holder R) ≠ some a := fun e => hab (Option.some.inj e).symm
  simp [r, hba]

/-- Without P0, a rule that starts with `a` entitled, and otherwise follows P1 and P2, entitles `a` to a
good it never held. -/
def rFrom (a : R) : Hist R → Holder R
  | [] => some a
  | g :: h =>
    if g = rFrom a h then g
    else if rFrom a h = none then g
    else if holder h = rFrom a h ∧ g = none then g
    else rFrom a h

theorem title_needs_p0 (a b : R) (hab : a ≠ b) : rFrom a [some b] = some a ∧ r [some b] = some b := by
  have hba : (some b : Holder R) ≠ some a := fun e => hab (Option.some.inj e).symm
  constructor
  · simp [rFrom, hba, holder]
  · simp [r]

/-- **Deadlock.** Whatever anyone else does in a round, a robot's title moves only by its own release: it held
the good and then nobody did. So no robot can change another's entitlement without force (taking changes
holding, not title) except by bringing the entitled robot to act, which a proposal asks for without using
its means. -/
theorem title_moves_only_by_release (a : R) (g : Holder R) (h : Hist R) (e : r h = some a)
    (moved : r (g :: h) ≠ some a) : holder h = some a ∧ g = none := by
  rw [r_title.p2 g h a e] at moved
  by_cases hn : holder h = some a ∧ g = none
  · exact hn
  · exact absurd (by simp only [hn, ↓reduceIte]) moved

/-- Robot `x` let go of the good in one of the last `n` rounds of `h`: it held it, then nobody did. -/
def lets (x : R) : Hist R → Nat → Prop
  | _, 0 => False
  | [], _ + 1 => False
  | g :: h, n + 1 => (holder h = some x ∧ g = none) ∨ lets x h n

/-- Robot `x` stands on the good at the end of `h`: it holds it there. -/
def stands (x : R) (h : Hist R) : Prop := holder h = some x

/-! ## One good -/

/-- The dialogue of `x` begun at the end of `h`, standing on the good, counts: `x` stands on it, and every
counted dialogue of another robot begun earlier (`n` rounds before) is no longer in force, because that
robot has let the good go since. -/
def counts (x : R) (h : Hist R) : Prop :=
  stands x h ∧ ∀ n, 0 < n → n < h.length → ∀ y, y ≠ x → counts y (h.drop n) → lets y h n
termination_by h.length
decreasing_by simp only [List.length_drop]; omega

/-- A counted dialogue of `z`, begun `n` rounds before the end of `q`, is still in force at `q`. -/
def covers (z : R) (q : Hist R) : Prop :=
  ∃ n, n < q.length ∧ counts z (q.drop n) ∧ ¬ lets z q n

theorem counts_stands {x : R} {h : Hist R} (c : counts x h) : stands x h := by
  unfold counts at c
  exact c.1

/-- What `r` is entitled to persists until it lets the good go. -/
theorem persist (y : R) : ∀ (n : Nat) (h : Hist R), r (h.drop n) = some y → ¬ lets y h n → r h = some y := by
  intro n
  induction n with
  | zero => intro h hr _; simpa using hr
  | succ n ih =>
    intro h hr hl
    cases h with
    | nil => simp [r] at hr
    | cons g h =>
      have hr' : r (h.drop n) = some y := by simpa using hr
      have hl' : ¬ lets y h n := fun l => hl (Or.inr l)
      have hy := ih h hr' hl'
      by_cases hg : g = some y
      · simp [r, hy, hg]
      · have h3 : ¬ (holder h = some y ∧ g = none) := fun c => hl (Or.inl c)
        simp [r, hy, hg, h3]

/-- Whoever is entitled to the good got it peacefully at some point, held it there, and hasn't let it go
since. -/
theorem origin (z : R) : ∀ (h : Hist R), r h = some z →
    ∃ n, n < h.length ∧ stands z (h.drop n) ∧ r (h.drop n) = some z ∧ ¬ lets z h n := by
  intro h
  induction h with
  | nil => intro hr; simp [r] at hr
  | cons g h ih =>
    intro hr
    have now : r (g :: h) = g → ∃ n, n < (g :: h).length ∧ stands z ((g :: h).drop n) ∧
        r ((g :: h).drop n) = some z ∧ ¬ lets z (g :: h) n := by
      intro e
      refine ⟨0, by simp, ?_, by simpa using hr, by simp [lets]⟩
      simp only [List.drop_zero, stands, holder]
      rw [← e]; exact hr
    by_cases h1 : g = r h
    · exact now (by simp [r, h1])
    · by_cases h2 : r h = none
      · exact now (by simp [r, h2])
      · by_cases h3 : holder h = r h ∧ g = none
        · exact now (by simp [r, h2, h3])
        · have e : r (g :: h) = r h := by simp [r, h1, h2, h3]
          rw [e] at hr
          obtain ⟨n, hn, hs, hrn, hl⟩ := ih hr
          refine ⟨n + 1, by simp; omega, by simpa using hs, by simpa using hrn, ?_⟩
          intro l
          rcases l with ⟨a, b⟩ | l
          · exact h3 ⟨a.trans hr.symm, b⟩
          · exact hl l

/-- Whoever holds the good at the end of `h`: `r` is entitled to it there, or `r` is someone else who is
entitled to it and was before. -/
theorem r_of_stands {x : R} {g : Holder R} {h : Hist R} (hg : g = some x) :
    r (g :: h) = some x ∨ (r (g :: h) = r h ∧ r h ≠ none ∧ r h ≠ some x) := by
  by_cases h1 : g = r h
  · left; simp [r, h1]; rw [← h1]; exact hg
  · by_cases h2 : r h = none
    · left; simp [r, h2]; exact hg
    · have h3 : ¬ (holder h = r h ∧ g = none) := by
        intro c; rw [hg] at c; exact absurd c.2 (by simp)
      right
      refine ⟨by simp [r, h1, h2, h3], h2, ?_⟩
      intro e; exact h1 (hg.trans e.symm)

/-- Where the good is held, someone is entitled to it. -/
theorem r_some {q : Hist R} (held : holder q ≠ none) : ∃ z, r q = some z := by
  cases q with
  | nil => exact absurd rfl held
  | cons g h =>
    cases g with
    | none => simp [holder] at held
    | some x =>
      rcases r_of_stands (g := some x) (h := h) rfl with e | ⟨e, hne, _⟩
      · exact ⟨x, e⟩
      · cases hw : r h with
        | none => exact absurd hw hne
        | some z => exact ⟨z, e.trans hw⟩

/-- **The closed form, one good.** A dialogue standing on the good counts if and only if its robot is the
one who would hold the good without force. -/
theorem counts_iff : ∀ (N : Nat) (h : Hist R), h.length ≤ N → ∀ x, stands x h → (counts x h ↔ r h = some x) := by
  intro N
  induction N with
  | zero =>
    intro h hl x hs
    cases h with
    | nil => simp [stands, holder] at hs
    | cons _ _ => simp at hl
  | succ N ih =>
    intro h hl x hs
    cases h with
    | nil => simp [stands, holder] at hs
    | cons g h =>
      have hg : g = some x := hs
      constructor
      · intro c
        rcases r_of_stands (h := h) hg with e | ⟨e, hne, hnx⟩
        · exact e
        · exfalso
          cases hw : r h with
          | none => exact hne hw
          | some z =>
            have hzx : z ≠ x := fun c => hnx (by rw [hw, c])
            obtain ⟨n, hn, hst, hrn, hlz⟩ := origin z h hw
            unfold counts at c
            have cz : counts z ((g :: h).drop (n + 1)) := by
              have := (ih (h.drop n) (by simp at hl ⊢; omega) z hst).2 hrn
              simpa using this
            have l := c.2 (n + 1) (by omega) (by simp; omega) z hzx cz
            rcases l with ⟨_, b⟩ | l
            · rw [hg] at b; exact absurd b (by simp)
            · exact hlz l
      · intro e
        unfold counts
        refine ⟨hs, ?_⟩
        intro n hn0 hnl y hyx cy
        have hdl : ((g :: h).drop n).length ≤ N := by simp at hl ⊢; omega
        have ry := (ih _ hdl y (counts_stands cy)).1 cy
        apply Classical.byContradiction
        intro nl
        have := persist y n (g :: h) ry nl
        rw [e] at this
        exact hyx (Option.some.inj this).symm

/-- **AE's verdict, and only it, one good.** Wherever the good is held, the one entitled to it without
force is covered by a counted dialogue of its own, and every counted dialogue in force there is one of
its. -/
theorem verdict (q : Hist R) (held : holder q ≠ none) :
    ∃ z, r q = some z ∧ covers z q ∧ ∀ w, covers w q → w = z := by
  obtain ⟨z, hz⟩ := r_some held
  refine ⟨z, hz, ?_, ?_⟩
  · obtain ⟨n, hn, hst, hrn, hl⟩ := origin z q hz
    exact ⟨n, hn, (counts_iff _ _ (Nat.le_refl _) z hst).2 hrn, hl⟩
  · intro w ⟨n, _, c, nl⟩
    have rw' := (counts_iff _ _ (Nat.le_refl _) w (counts_stands c)).1 c
    have := persist w n q rw' nl
    rw [hz] at this
    exact (Option.some.inj this).symm

/-! ## Several goods -/

variable {K : Type}

/-- The track of good `k` in a history of several goods. -/
def track (k : K) (h : List (K → Holder R)) : Hist R := h.map (fun f => f k)

theorem track_drop (k : K) : ∀ (n : Nat) (h : List (K → Holder R)), track k (h.drop n) = (track k h).drop n := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    cases h with
    | nil => rfl
    | cons f h => simp [track]

theorem track_length (k : K) (h : List (K → Holder R)) : (track k h).length = h.length := by
  simp [track]

/-- The dialogue of `x` begun at the end of `h`, standing on the goods in `S`, counts: `x` holds each of
them there, and every counted dialogue of another robot begun earlier, standing on any of the same goods,
is no longer in force for that good. -/
def countsS (x : R) (S : K → Prop) (h : List (K → Holder R)) : Prop :=
  (∀ k, S k → stands x (track k h)) ∧
    ∀ n, 0 < n → n < h.length → ∀ y, y ≠ x → ∀ T : K → Prop, countsS y T (h.drop n) →
      ∀ k, S k → T k → lets y (track k h) n
termination_by h.length
decreasing_by simp only [List.length_drop]; omega

theorem countsS_stands {x : R} {S : K → Prop} {h : List (K → Holder R)} (c : countsS x S h) :
    ∀ k, S k → stands x (track k h) := by
  unfold countsS at c
  exact c.1

/-- **The closed form, several goods.** A dialogue counts if and only if its robot is the one who would
hold, without force, every good it stands on. -/
theorem countsS_iff : ∀ (N : Nat) (h : List (K → Holder R)), h.length ≤ N → ∀ x (S : K → Prop),
    (∀ k, S k → stands x (track k h)) → (countsS x S h ↔ ∀ k, S k → r (track k h) = some x) := by
  intro N
  induction N with
  | zero =>
    intro h hl x S _
    cases h with
    | nil =>
      constructor
      · intro c k hk
        have := countsS_stands c k hk
        simp [stands, holder, track] at this
      · intro e
        unfold countsS
        refine ⟨by assumption, ?_⟩
        intro n hn0 hnl
        simp at hnl
    | cons _ _ => simp at hl
  | succ N ih =>
    intro h hl x S hs
    constructor
    · intro c k hk
      cases h with
      | nil => have := hs k hk; simp [stands, holder, track] at this
      | cons f h =>
        have hg : f k = some x := by have := hs k hk; simpa [stands, holder, track] using this
        rcases r_of_stands (h := track k h) hg with e | ⟨e, hne, hnx⟩
        · simpa [track] using e
        · exfalso
          cases hw : r (track k h) with
          | none => exact hne hw
          | some z =>
            have hzx : z ≠ x := fun c => hnx (by rw [hw, c])
            obtain ⟨n, hn, hst, hrn, hlz⟩ := origin z (track k h) hw
            unfold countsS at c
            -- z's dialogue standing on `k` alone, begun where z got the good, counts
            have hn' : n < h.length := by rw [track_length] at hn; exact hn
            have cz : countsS z (fun j => j = k) ((f :: h).drop (n + 1)) := by
              have hdl : (h.drop n).length ≤ N := by simp at hl ⊢; omega
              have hst' : ∀ j, j = k → stands z (track j (h.drop n)) := by
                intro j hj; subst hj; rw [track_drop]; exact hst
              have := (ih (h.drop n) hdl z (fun j => j = k) hst').2 (by intro j hj; subst hj; rw [track_drop]; exact hrn)
              simpa using this
            have l := c.2 (n + 1) (by omega) (by simp; omega) z hzx _ cz k hk rfl
            have l' : lets z (f k :: track k h) (n + 1) := by simpa [track] using l
            rcases l' with ⟨_, b⟩ | l'
            · rw [hg] at b; exact absurd b (by simp)
            · exact hlz l'
    · intro e
      unfold countsS
      refine ⟨hs, ?_⟩
      intro n hn0 hnl y hyx T cy k hk hT
      have hdl : (h.drop n).length ≤ N := by simp at hl ⊢; omega
      have ry := (ih _ hdl y T (countsS_stands cy)).1 cy k hT
      rw [track_drop] at ry
      apply Classical.byContradiction
      intro nl
      have := persist y n (track k h) ry nl
      rw [e k hk] at this
      exact hyx (Option.some.inj this).symm

/-- A counted dialogue of `z`, begun `n` rounds before the end of `q` and standing on good `k`, is still in
force for `k` at `q`. -/
def coversS (z : R) (k : K) (q : List (K → Holder R)) : Prop :=
  ∃ n, n < q.length ∧ ∃ T : K → Prop, T k ∧ countsS z T (q.drop n) ∧ ¬ lets z (track k q) n

/-- **Uniformity across goods.** Relabel the goods by any map `π` (merging or copying them): the good `k` of
the relabelled history is entitled to whoever `π k` is entitled to in the original. The verdict for a good
reads only that good's history of control, nothing else about it, so one rule covers every good a dialogue
may stand on. What R11 adds is only that a dialogue may stand on any good its robot holds. -/
theorem r_relabel_goods {K' : Type} (π : K' → K) (q : List (K → Holder R)) (k : K') :
    r (track k (q.map (fun f => f ∘ π))) = r (track (π k) q) := by
  simp [track, List.map_map, Function.comp_def]

/-- **AE's verdict, and only it, several goods.** Wherever good `k` is held, the one entitled to it
without force is covered for it by a counted dialogue of its own, and every counted dialogue in force there
that stands on `k` is one of its. -/
theorem verdictS (q : List (K → Holder R)) (k : K) (held : holder (track k q) ≠ none) :
    ∃ z, r (track k q) = some z ∧ coversS z k q ∧ ∀ w, coversS w k q → w = z := by
  obtain ⟨z, hz⟩ := r_some held
  refine ⟨z, hz, ?_, ?_⟩
  · obtain ⟨n, hn, hst, hrn, hl⟩ := origin z (track k q) hz
    rw [track_length] at hn
    refine ⟨n, hn, fun j => j = k, rfl, ?_, hl⟩
    have hst' : ∀ j, j = k → stands z (track j (q.drop n)) := by
      intro j hj; subst hj; rw [track_drop]; exact hst
    exact (countsS_iff _ _ (Nat.le_refl _) z _ hst').2 (by intro j hj; subst hj; rw [track_drop]; exact hrn)
  · intro w ⟨n, _, T, hT, c, nl⟩
    have rw' := (countsS_iff _ _ (Nat.le_refl _) w T (countsS_stands c)).1 c k hT
    rw [track_drop] at rw'
    have := persist w n (track k q) rw' nl
    rw [hz] at this
    exact (Option.some.inj this).symm

/-- **A gift** is its rightful holder's letting go and the receiver's taking up, at once: written as two
steps, the receiver is entitled after it. (`ae justify --gifts` checks the one-step form at 1–3 rounds.) -/
theorem gift (x y : R) (h : Hist R) (hr : r h = some x) (hh : holder h = some x) :
    r (some y :: none :: h) = some y := by
  have h1 : r (none :: h) = none := by
    by_cases e : (none : Holder R) = some x
    · simp at e
    · simp [r, hr, hh]
  rw [show r (some y :: none :: h) = (if some y = r (none :: h) then some y
      else if r (none :: h) = none then some y
      else if holder (none :: h) = r (none :: h) ∧ some y = none then some y
      else r (none :: h)) from rfl, h1]
  simp

/-! ### Labelled transitions

A history of holders can't tell a gift from a taking: a change from one holder to another is read as a
taking, and a gift is written as a release then a take-up (`gift`). Here each round is a labelled event
instead: keeping, taking up an unheld good, releasing it, delivering it to another, or seizing it by force.
`rE` is title over labelled events, and `labelled_agrees` proves it is `r` on the holder sequence that
writes each delivery as a release and a take-up: the core's encoding loses nothing. In labelled terms, a
delivery passes title only from the entitled holder (`deliver_passes`), and a seizure never passes it
(`seize_passes_nothing`). -/

inductive Ev (R : Type) where
  | keep
  | takeUp (x : R)
  | release
  | deliver (y : R)
  | seize (y : R)

/-- Who holds the good after a list of events, newest first. -/
def holdE : List (Ev R) → Holder R
  | [] => none
  | .keep :: es => holdE es
  | .takeUp x :: _ => some x
  | .release :: _ => none
  | .deliver y :: _ => some y
  | .seize y :: _ => some y

/-- Title over labelled events: an unclaimed good goes to whoever takes it up; the entitled holder's
release ends title and its delivery passes it; a seizure, or a release or delivery by anyone else, changes
nothing. -/
def rE : List (Ev R) → Holder R
  | [] => none
  | .keep :: es => rE es
  | .takeUp x :: es => if rE es = none then some x else rE es
  | .release :: es => if holdE es = rE es then none else rE es
  | .deliver y :: es => if holdE es = rE es then some y else rE es
  | .seize _ :: es => rE es

/-- The events possible in turn: take up only what nobody holds; release, deliver or seize only what someone
holds, and deliver or seize only to another. -/
def ValidE : List (Ev R) → Prop
  | [] => True
  | .keep :: es => ValidE es
  | .takeUp _ :: es => ValidE es ∧ holdE es = none
  | .release :: es => ValidE es ∧ holdE es ≠ none
  | .deliver y :: es => ValidE es ∧ holdE es ≠ none ∧ holdE es ≠ some y
  | .seize y :: es => ValidE es ∧ holdE es ≠ none ∧ holdE es ≠ some y

/-- The holder sequence of labelled events, a delivery written as a release and a take-up. -/
def encode : List (Ev R) → Hist R
  | [] => []
  | .keep :: es => holdE es :: encode es
  | .takeUp x :: es => some x :: encode es
  | .release :: es => none :: encode es
  | .deliver y :: es => some y :: none :: encode es
  | .seize y :: es => some y :: encode es

theorem encode_holder : ∀ es : List (Ev R), holder (encode es) = holdE es
  | [] => rfl
  | .keep :: _ => rfl
  | .takeUp _ :: _ => rfl
  | .release :: _ => rfl
  | .deliver _ :: _ => rfl
  | .seize _ :: _ => rfl

/-- **The encoding loses nothing.** On every possible sequence of labelled events, `r` of the encoded holder
sequence is labelled title, and a good nobody is entitled to is held by nobody. -/
theorem labelled_agrees : ∀ es : List (Ev R), ValidE es → r (encode es) = rE es ∧ (rE es = none → holdE es = none)
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | .keep :: es, v => by
    obtain ⟨ih, inv⟩ := labelled_agrees es v
    have hh := encode_holder es
    refine ⟨?_, inv⟩
    simp only [encode, rE, r, ih, hh]
    cases ht : rE es <;> cases hd : holdE es <;> simp_all
  | .takeUp x :: es, ⟨v, hv⟩ => by
    obtain ⟨ih, inv⟩ := labelled_agrees es v
    have hh := encode_holder es
    simp only [encode, rE, holdE, r, ih, hh]
    cases ht : rE es <;> simp_all
  | .release :: es, ⟨v, hv⟩ => by
    obtain ⟨ih, inv⟩ := labelled_agrees es v
    have hh := encode_holder es
    simp only [encode, rE, holdE, r, ih, hh]
    cases ht : rE es <;> cases hd : holdE es <;> simp_all
  | .deliver y :: es, ⟨v, hv, hy⟩ => by
    obtain ⟨ih, inv⟩ := labelled_agrees es v
    have hh := encode_holder es
    have hc : ∀ (g : Holder R) (h : Hist R), holder (g :: h) = g := fun _ _ => rfl
    simp only [encode, rE, holdE, r, hc, ih, hh]
    cases ht : rE es <;> cases hd : holdE es <;> simp_all <;> split <;> simp
  | .seize y :: es, ⟨v, hv, hy⟩ => by
    obtain ⟨ih, inv⟩ := labelled_agrees es v
    have hh := encode_holder es
    simp only [encode, rE, holdE, r, ih, hh]
    cases ht : rE es <;> cases hd : holdE es <;> simp_all

/-- A delivery passes title exactly when the entitled holder makes it. -/
theorem deliver_passes (y : R) (es : List (Ev R)) :
    rE (.deliver y :: es) = (if holdE es = rE es then some y else rE es) := rfl

/-- A seizure never passes title. -/
theorem seize_passes_nothing (y : R) (es : List (Ev R)) : rE (.seize y :: es) = rE es := rfl

/-! #### Two phases per round, for several goods

`encode` gives a delivery two rounds and every other event one, so the tracks of several goods fall out of
step. `encode2` gives every event two rounds, a release phase and a take-up phase, so every good's track
has the same length (`encodeS`); `labelled_agrees2` is `labelled_agrees` for it. -/

/-- The release phase of an event: a release or a delivery leaves the good unheld; otherwise nothing moves. -/
def fstE : Ev R → Holder R → Holder R
  | .release, _ => none
  | .deliver _, _ => none
  | _, h => h

/-- The take-up phase: the holder after the event. -/
def sndE : Ev R → Holder R → Holder R
  | .keep, h => h
  | .takeUp x, _ => some x
  | .release, _ => none
  | .deliver y, _ => some y
  | .seize y, _ => some y

def encode2 : List (Ev R) → Hist R
  | [] => []
  | e :: es => sndE e (holdE es) :: fstE e (holdE es) :: encode2 es

theorem encode2_holder : ∀ es : List (Ev R), holder (encode2 es) = holdE es
  | [] => rfl
  | .keep :: _ => rfl
  | .takeUp _ :: _ => rfl
  | .release :: _ => rfl
  | .deliver _ :: _ => rfl
  | .seize _ :: _ => rfl

theorem labelled_agrees2 : ∀ es : List (Ev R), ValidE es → r (encode2 es) = rE es ∧ (rE es = none → holdE es = none)
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | .keep :: es, v => by
    obtain ⟨ih, inv⟩ := labelled_agrees2 es v
    have hh := encode2_holder es
    have hc : ∀ (g : Holder R) (h : Hist R), holder (g :: h) = g := fun _ _ => rfl
    refine ⟨?_, inv⟩
    simp only [encode2, fstE, sndE, rE, r, hc, ih, hh]
    cases ht : rE es <;> cases hd : holdE es <;> simp_all <;> split <;> simp_all
  | .takeUp x :: es, ⟨v, hv⟩ => by
    obtain ⟨ih, inv⟩ := labelled_agrees2 es v
    have hh := encode2_holder es
    have hc : ∀ (g : Holder R) (h : Hist R), holder (g :: h) = g := fun _ _ => rfl
    simp only [encode2, fstE, sndE, rE, holdE, r, hc, ih, hh]
    cases ht : rE es <;> simp_all
  | .release :: es, ⟨v, hv⟩ => by
    obtain ⟨ih, inv⟩ := labelled_agrees2 es v
    have hh := encode2_holder es
    have hc : ∀ (g : Holder R) (h : Hist R), holder (g :: h) = g := fun _ _ => rfl
    simp only [encode2, fstE, sndE, rE, holdE, r, hc, ih, hh]
    cases ht : rE es <;> cases hd : holdE es <;> simp_all <;> split <;> simp_all
  | .deliver y :: es, ⟨v, hv, hy⟩ => by
    obtain ⟨ih, inv⟩ := labelled_agrees2 es v
    have hh := encode2_holder es
    have hc : ∀ (g : Holder R) (h : Hist R), holder (g :: h) = g := fun _ _ => rfl
    simp only [encode2, fstE, sndE, rE, holdE, r, hc, ih, hh]
    cases ht : rE es <;> cases hd : holdE es <;> simp_all <;> split <;> simp_all
  | .seize y :: es, ⟨v, hv, hy⟩ => by
    obtain ⟨ih, inv⟩ := labelled_agrees2 es v
    have hh := encode2_holder es
    have hc : ∀ (g : Holder R) (h : Hist R), holder (g :: h) = g := fun _ _ => rfl
    simp only [encode2, fstE, sndE, rE, holdE, r, hc, ih, hh]
    cases ht : rE es <;> cases hd : holdE es <;> simp_all <;> split <;> simp_all

/-! ## The self-application test

A standard passes if, proposed by a robot in a dialogue begun at some point, the norms that survive it
guarantee the proposer the good it holds there against everything begun later, until it lets go of it. Only
the dialogues begun at the proposal or later are taken into account: the proposer can't be bound by its own
proposal to what came before. `countsFrom b` is answerability with only the dialogues begun at points of
length `b` or more. -/

/-- Answerability, with only the dialogues begun at histories of length `b` or more. -/
def countsFrom (b : Nat) (x : R) (h : Hist R) : Prop :=
  b ≤ h.length ∧ stands x h ∧
    ∀ n, 0 < n → n + b ≤ h.length → ∀ y, y ≠ x → countsFrom b y (h.drop n) → lets y h n
termination_by h.length
decreasing_by simp only [List.length_drop]; omega

/-- A counted dialogue of `z` (begun at length `b` or more) is still in force at `q`. -/
def coversFrom (b : Nat) (z : R) (q : Hist R) : Prop :=
  ∃ n, n + b ≤ q.length ∧ countsFrom b z (q.drop n) ∧ ¬ lets z q n

theorem holder_app (e : Hist R) {h0 h1 : Hist R} (hh : holder h0 = holder h1) :
    holder (e ++ h0) = holder (e ++ h1) := by
  cases e <;> simp [holder] at * <;> exact hh

/-- What happens after a point depends on its past only through who holds the good there. -/
theorem lets_app (y : R) {h0 h1 : Hist R} (hh : holder h0 = holder h1) :
    ∀ (e : Hist R) (n : Nat), n ≤ e.length → (lets y (e ++ h0) n ↔ lets y (e ++ h1) n) := by
  intro e
  induction e with
  | nil => intro n hn; simp at hn; subst hn; simp [lets]
  | cons g e ih =>
    intro n hn
    cases n with
    | zero => simp [lets]
    | succ k =>
      have := ih k (by simp at hn; omega)
      simp only [List.cons_append, lets]
      rw [holder_app e hh, this]

/-- Rebasing: answerability from the proposal on, after any past where the proposer holds the good, is
answerability from the start after the one-round past in which it took the good up. -/
theorem rebase {h0 h1 : Hist R} (hh : holder h0 = holder h1) (hl1 : h1.length = 1) :
    ∀ (N : Nat) (e : Hist R), e.length ≤ N → ∀ y, (countsFrom h0.length y (e ++ h0) ↔ counts y (e ++ h1)) := by
  intro N
  induction N with
  | zero =>
    intro e he y
    have : e = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    unfold countsFrom counts
    simp only [List.nil_append, stands]
    constructor
    · rintro ⟨_, hs, _⟩
      refine ⟨hh ▸ hs, ?_⟩
      intro n hn0 hnl; omega
    · rintro ⟨hs, _⟩
      refine ⟨Nat.le_refl _, hh ▸ hs, ?_⟩
      intro n hn0 hnl; omega
  | succ N ih =>
    intro e he y
    have hst : stands y (e ++ h0) ↔ stands y (e ++ h1) := by
      simp only [stands]; rw [holder_app e hh]
    unfold countsFrom counts
    constructor
    · rintro ⟨_, hs, c⟩
      refine ⟨hst.1 hs, ?_⟩
      intro n hn0 hnl z hz cz
      have hn : n ≤ e.length := by simp at hnl; omega
      have cz' : countsFrom h0.length z ((e ++ h0).drop n) := by
        rw [List.drop_append_of_le_length hn]
        rw [List.drop_append_of_le_length hn] at cz
        exact (ih (e.drop n) (by simp; omega) z).2 cz
      exact (lets_app z hh e n hn).1 (c n hn0 (by simp; omega) z hz cz')
    · rintro ⟨hs, c⟩
      refine ⟨by simp, hst.2 hs, ?_⟩
      intro n hn0 hnl z hz cz
      have hn : n ≤ e.length := by simp at hnl; omega
      have cz' : counts z ((e ++ h1).drop n) := by
        rw [List.drop_append_of_le_length hn]
        rw [List.drop_append_of_le_length hn] at cz
        exact (ih (e.drop n) (by simp; omega) z).1 cz
      exact (lets_app z hh e n hn).2 (c n hn0 (by simp [hl1]; omega) z hz cz')

/-- **Answerability passes the self-application test**, at every horizon, for any number of robots. Proposed
by `x` at a point `h0` where it holds the good, the dialogue it proposes in counts and covers the good at
every later point until `x` lets it go, and every counted dialogue in force there is one of `x`'s. -/
theorem passes (x : R) (h0 : Hist R) (hx : holder h0 = some x) (e : Hist R)
    (nl : ¬ lets x (e ++ h0) e.length) :
    coversFrom h0.length x (e ++ h0) ∧ ∀ w, coversFrom h0.length w (e ++ h0) → w = x := by
  have hh : holder h0 = holder [some x] := by rw [hx]; rfl
  have rb := rebase (R := R) hh rfl
  let q := e ++ [some x]
  have nl' : ¬ lets x q e.length := fun l => nl ((lets_app x hh e e.length (Nat.le_refl _)).2 l)
  have r0 : r (q.drop e.length) = some x := by simp [q, r]
  have rq : r q = some x := persist x e.length q r0 nl'
  -- coversFrom on `e ++ h0` is covers on `q`
  have conv : ∀ z, coversFrom h0.length z (e ++ h0) ↔ covers z q := by
    intro z
    constructor
    · rintro ⟨n, hn, c, l⟩
      have hn' : n ≤ e.length := by simp at hn; omega
      rw [List.drop_append_of_le_length hn'] at c
      refine ⟨n, by simp [q]; omega, ?_, ?_⟩
      · show counts z ((e ++ [some x]).drop n)
        rw [List.drop_append_of_le_length hn']
        exact (rb _ (e.drop n) (Nat.le_refl _) z).1 c
      · exact fun l' => l ((lets_app z hh e n hn').2 l')
    · rintro ⟨n, hn, c, l⟩
      have hn' : n ≤ e.length := by simp [q] at hn; omega
      refine ⟨n, by simp; omega, ?_, ?_⟩
      · rw [List.drop_append_of_le_length hn']
        have c' : counts z ((e.drop n) ++ [some x]) := by
          have := c; simp only [q] at this; rwa [List.drop_append_of_le_length hn'] at this
        exact (rb _ (e.drop n) (Nat.le_refl _) z).2 c'
      · exact fun l' => l ((lets_app z hh e n hn').1 l')
  refine ⟨(conv x).2 ?_, fun w hw => ?_⟩
  · refine ⟨e.length, by simp [q], ?_, nl'⟩
    have hs : stands x (q.drop e.length) := by simp [q, stands, holder]
    exact (counts_iff _ _ (Nat.le_refl _) x hs).2 r0
  · obtain ⟨n, _, c, l⟩ := (conv w).1 hw
    have rw' := (counts_iff _ _ (Nat.le_refl _) w (counts_stands c)).1 c
    have := persist w n q rw' l
    rw [rq] at this
    exact (Option.some.inj this).symm

/-- **Self-ownership** is the same theorem for a body. A body's track starts with its own robot in control
before the first round, and is never empty-handed afterwards: someone always controls a body, so it is
never let go. The robot's dialogue begun before the first round then covers its body at every point, and
every counted dialogue in force there is its own. -/
theorem self_ownership (o : R) (e : Hist R) (controlled : ∀ g ∈ e, g ≠ none) :
    coversFrom 1 o (e ++ [some o]) ∧ ∀ w, coversFrom 1 w (e ++ [some o]) → w = o := by
  have nl : ∀ (f : Hist R), (∀ g ∈ f, g ≠ none) → ∀ n, ¬ lets o (f ++ [some o]) n := by
    intro f
    induction f with
    | nil =>
      intro _ n l
      cases n with
      | zero => simp [lets] at l
      | succ k =>
        rcases l with ⟨a, b⟩ | l
        · simp at b
        · cases k <;> simp [lets] at l
    | cons g f ih =>
      intro hf n l
      cases n with
      | zero => simp [lets] at l
      | succ k =>
        rcases l with ⟨_, b⟩ | l
        · exact hf g (by simp) b
        · exact ih (fun g' hg' => hf g' (by simp [hg'])) k l
  exact passes o [some o] (by simp [holder]) e (nl e controlled _)

/-! ### A body shared by two arguers (Wollen's twins; open question 015)

A part of two robots' bodies, such as one heart, is never let go by either, so each robot's dialogue stands
on it at every point of its life (`self_ownership`), and both begin at once: answerability has no earlier
one. What each dialogue presupposes about the part has two readings. Read exclusively (it alone may use
the part), no verdict meets both (`shared_exclusive_impossible`): the test can't settle it, and a priority
for one robot, which meets that robot's demand alone (`shared_priority`), is a premise beyond it. Read as
use (it may use the part), joint use meets both (`shared_use_joint`), and then an act that ends the other's
use contradicts that robot's dialogue while keeping the part working contradicts none
(`shared_stop_refuted`, `shared_keep_passes`). The formal content is small; the classification is the
result. The model's own notion of presupposition picks the reading: a twin that argues while the other uses
the part shows exclusive use is no condition of its dialogue (`joint_arguing_rules_out_exclusive`). -/

/-- The exclusive reading: the cover of the part is `x` alone. -/
def SharedExclusive (cover : R → Prop) (x : R) : Prop := ∀ y, cover y ↔ y = x

theorem shared_exclusive_impossible (x y : R) (h : x ≠ y) (cover : R → Prop) :
    ¬ (SharedExclusive cover x ∧ SharedExclusive cover y) :=
  fun ⟨a, b⟩ => h ((b x).1 ((a x).2 rfl))

theorem shared_priority (x : R) : SharedExclusive (· = x) x := fun _ => Iff.rfl

theorem shared_use_joint (x y : R) : (fun z => z = x ∨ z = y) x ∧ (fun z => z = x ∨ z = y) y :=
  ⟨Or.inl rfl, Or.inr rfl⟩

/-- An act on the shared part: keep it working, or stop it, which ends both robots' use. -/
inductive SharedAct where
  | keep
  | stop

/-- Under the use reading an act is refuted if it ends some co-user's use while that robot's dialogue is in
force, which for a body is always. -/
def sharedRefuted : SharedAct → Prop
  | .keep => False
  | .stop => True

theorem shared_stop_refuted : sharedRefuted .stop := trivial

theorem shared_keep_passes : ¬ sharedRefuted .keep := id

/-- A presupposition of a dialogue is a condition that holds wherever the dialogue is held: what it uses, as
for copies (#7), where another's copy doesn't keep a robot from arguing. -/
def Presupposes {T : Type} (held : T → Prop) (c : T → Prop) : Prop := ∀ t, held t → c t

/-- **Which reading a shared body takes.** If a twin's dialogue is held at a point where the other twin also
uses the shared part, exclusive use is not a presupposition of it: the dialogue went on without it. So,
under the criterion that decides copies, the use reading holds for twins who argue at all, and with it
`shared_stop_refuted`. -/
theorem joint_arguing_rules_out_exclusive {T : Type} (held exclusive : T → Prop) (t : T) (h : held t)
    (shared : ¬ exclusive t) : ¬ Presupposes held exclusive :=
  fun p => shared (p t h)

/-- **The criterion is the same for every body.** Where one holder at a time is a fact (F4), as for a body
that is one robot's alone, every point where its dialogue is held has the robot as the body's one holder,
so exclusive control *is* a presupposition under the same criterion. What separates an ordinary body from
a shared organ is that fact, not the criterion (`joint_arguing_rules_out_exclusive` is the other case). -/
theorem criterion_exclusive_for_own_body {T : Type} (held : T → Prop) (holderAt : T → Holder R) (v : R)
    (control : ∀ t, held t → holderAt t = some v) :
    Presupposes held (fun t => ∀ w, holderAt t = some w → w = v) :=
  fun t h _ hw => Option.some.inj (hw.symm.trans (control t h))

/-- The two cases together: with the same criterion, a body held by its robot alone at every point of its
dialogue presupposes exclusive control, and a part another uses at some point of the dialogue does not. -/
theorem criterion_separates_by_fact {T : Type} (held : T → Prop) (holderAt : T → Holder R) (v : R)
    (sharedAt : T → Prop) :
    ((∀ t, held t → holderAt t = some v) → Presupposes held (fun t => ∀ w, holderAt t = some w → w = v)) ∧
      ((∃ t, held t ∧ sharedAt t) → ¬ Presupposes held (fun t => ¬ sharedAt t)) :=
  ⟨criterion_exclusive_for_own_body held holderAt v, fun ⟨t, h, sh⟩ =>
    joint_arguing_rules_out_exclusive held (fun t => ¬ sharedAt t) t h (fun n => n sh)⟩

/-! ### Shares of a part: fractional permissions (review 2026-12-17, items 1 and A)

The readings above are all or nothing: a dialogue presupposes the part's exclusive use, or its use. Separation
logic's fractional permissions give a finer reading, with partial control. A part is held in shares out of a
whole; using it as it is needs a positive share, and altering or stopping it needs the whole share. Then:
* a robot holding the whole excludes every other user (`full_share_excludes`): an ordinary body, where F4
  makes its robot the one holder, is the case of the whole share, so self-ownership is unchanged;
* two users of one part, each with a positive share, can both use it and neither alone can alter or stop it
  (`shared_neither_alters`): stopping the shared heart is refuted for either twin acting alone, as
  `shared_stop_refuted`, and keeping it working is permitted to both;
* acting together, two shares that make up the whole permit the alteration (`joint_alters`): what neither
  twin may do alone, both together may, as a joint act, not as a transfer (a body is never let go, R5);
* demands are met by some division exactly when they add up to no more than the whole (`needs_met_iff`); the
  exclusive reading is the demand of the whole by each, which no division meets (`exclusive_needs_unmet`,
  the counterpart of `shared_exclusive_impossible`).

So the use reading is the shares reading with positive shares, and the exclusive reading is the shares
reading with whole ones: partial control interpolates between them, and the verdicts of #60 hold under it. -/

namespace AE.Shares

/-- Using a part as it is needs a positive share. -/
def CanUse (s : Nat) : Prop := 0 < s

/-- Altering or stopping a part needs the whole share. -/
def CanAlter (whole s : Nat) : Prop := s = whole

theorem full_share_excludes (whole a b : Nat) (valid : a + b ≤ whole)
    (full : CanAlter whole a) : ¬ CanUse b := by
  unfold CanAlter CanUse at *; omega

theorem shared_neither_alters (whole a b : Nat) (valid : a + b ≤ whole) (ua : CanUse a) (ub : CanUse b) :
    ¬ CanAlter whole a ∧ ¬ CanAlter whole b := by
  unfold CanAlter CanUse at *; omega

theorem joint_alters (whole a b : Nat) (sum : a + b = whole) : CanAlter whole (a + b) := sum

theorem needs_met_iff (whole na nb : Nat) :
    (∃ a b, a + b ≤ whole ∧ na ≤ a ∧ nb ≤ b) ↔ na + nb ≤ whole :=
  ⟨fun ⟨_, _, v, ha, hb⟩ => by omega, fun h => ⟨na, nb, h, Nat.le_refl _, Nat.le_refl _⟩⟩

theorem exclusive_needs_unmet (whole : Nat) (pos : 0 < whole) :
    ¬ ∃ a b, a + b ≤ whole ∧ whole ≤ a ∧ whole ≤ b := by
  rintro ⟨a, b, v, ha, hb⟩; omega

/-- The twins' case exists in every whole of at least two shares: both use, neither alone alters. -/
theorem twins_shares (whole : Nat) (h : 2 ≤ whole) :
    ∃ a b, a + b ≤ whole ∧ CanUse a ∧ CanUse b ∧ ¬ CanAlter whole a ∧ ¬ CanAlter whole b :=
  ⟨1, 1, h, Nat.one_pos, Nat.one_pos, by unfold CanAlter; omega, by unfold CanAlter; omega⟩

end AE.Shares

/-! ### Shares over time: the twin who doesn't argue (open question 015)

Shares may change from round to round. A twin's dialogue is *in force* at a round if it is held then or
could be begun then: R1's counterfactual dialogue, which protects a body whether or not its robot argues
(`self_ownership`). Under the use reading each twin needs a positive share wherever its dialogue is in
force. Then:
* a schedule meeting both always exists when the whole has two shares (`schedule_exists`), whatever the
  twins do;
* stopping the part at a round refutes it for a twin whose dialogue is in force then
  (`stop_violates_in_force`), whether or not that twin ever argues: what protects it is that it could;
* while the other's dialogue is in force, neither twin holds the whole share, so neither alone may alter
  the part (`not_alone_while_in_force`);
* once the other can never argue again (it lost the ability for good, AR2), a schedule gives the survivor the
  whole share from then on, so it may alter the part alone, for instance to separate (`alone_after_end`);
* the criterion that picks the use reading needs no actual argument: if the other uses the part at every
  round, a dialogue that could be begun at some round would be held while the part is shared, so exclusive
  use is no presupposition of it (`could_argue_rules_out_exclusive`).

So the case 015 left open, a twin that never argues while sharing, gets the same verdicts as a twin that
does, as long as it could argue: the counterfactual clause does the work the actual dialogue did. A twin that
never could argue is a never-arguer, unprotected as in #11. -/

namespace AE.SharesTime

/-- Each twin's share at each round. -/
structure Schedule where
  a : Nat → Nat
  b : Nat → Nat

def Valid (whole : Nat) (s : Schedule) : Prop := ∀ t, s.a t + s.b t ≤ whole

/-- The use reading over time: a positive share wherever the twin's dialogue is in force. -/
def Meets (inA inB : Nat → Prop) (s : Schedule) : Prop := ∀ t, (inA t → 0 < s.a t) ∧ (inB t → 0 < s.b t)

theorem schedule_exists (whole : Nat) (h : 2 ≤ whole) (inA inB : Nat → Prop) :
    ∃ s, Valid whole s ∧ Meets inA inB s :=
  ⟨⟨fun _ => 1, fun _ => 1⟩, fun _ => h, fun _ => ⟨fun _ => Nat.one_pos, fun _ => Nat.one_pos⟩⟩

theorem stop_violates_in_force (inA inB : Nat → Prop) (s : Schedule) (t : Nat) (stop : s.b t = 0)
    (inForce : inB t) : ¬ Meets inA inB s := by
  intro m; have := (m t).2 inForce; omega

theorem not_alone_while_in_force (whole : Nat) (inA inB : Nat → Prop) (s : Schedule) (v : Valid whole s)
    (m : Meets inA inB s) (t : Nat) (hb : inB t) : s.a t ≠ whole := by
  have := v t; have := (m t).2 hb; omega

theorem alone_after_end (whole k : Nat) (h : 2 ≤ whole) (inA inB : Nat → Prop)
    (ended : ∀ t, k ≤ t → ¬ inB t) :
    ∃ s, Valid whole s ∧ Meets inA inB s ∧ ∀ t, k ≤ t → s.a t = whole := by
  refine ⟨⟨fun t => if k ≤ t then whole else 1, fun t => if k ≤ t then 0 else 1⟩, ?_, ?_, ?_⟩
  · intro t; by_cases hk : k ≤ t <;> simp [hk] <;> omega
  · intro t
    by_cases hk : k ≤ t
    · exact ⟨fun _ => by simp [hk]; omega, fun hb => absurd hb (ended t hk)⟩
    · exact ⟨fun _ => by simp [hk], fun _ => by simp [hk]⟩
  · intro t hk; simp [hk]

theorem could_argue_rules_out_exclusive (couldB sharedAt : Nat → Prop) (always : ∀ t, sharedAt t)
    (t : Nat) (h : couldB t) : ¬ Presupposes couldB (fun t => ¬ sharedAt t) :=
  joint_arguing_rules_out_exclusive couldB (fun t => ¬ sharedAt t) t h (fun n => n (always t))

end AE.SharesTime

/-! ### Four kinds of resource, and how far dependence reaches (review 2026-12-17, item B)

The results distinguish a robot's body, the means of a dialogue under way, goods a dialogue will need, and
far goods. One relation separates them. A dialogue uses its *direct* means: the body (F1) and what it argues
from now (F3). A use of `u` *needs* `v` if `u` can't be used without `v` (the fuel cell needs the charger it
runs from). By closure (`closure`), permitting an act permits what it needs, so a dialogue's presupposed uses
are its direct means and everything they need, step by step (`Reach`). Then:
* **body and means under way** are direct, so a rule forbidding them fails (`direct_protected`);
* **goods a dialogue will need**, linked to its means by a chain of needs, are reached however long the
  chain (`chain_refutes`): no premise beyond closure and the facts of dependence;
* **a good no chain reaches** leaves the test silent: forbidding it or permitting it makes no difference to
  whether a rule passes (`unreached_silent`). This is the far good, and why #4 needs R10 or R11;
* **substitutes** stop the chain: where a dialogue needs one of several goods, any one, a rule forbidding a
  particular one passes as long as another is permitted (`substitute_not_protected`), and only forbidding
  all of them fails (`all_substitutes_refute`).

So a chain of dependence extends the derived protection exactly as far as non-substitutable need goes, and
no further. Most goods are substitutable (one drill among many, one field among many), so dependence
can't reach property in general: that boundary is now a theorem, not a gap, and R16 with F9, R11 or R10 is what crosses
it. -/

namespace AE.Reach

variable {U : Type}

/-- What a dialogue presupposes: its direct means, and whatever a presupposed use needs. -/
inductive Reach (direct : U → Prop) (needs : U → U → Prop) : U → Prop where
  | base {u : U} : direct u → Reach direct needs u
  | step {u v : U} : Reach direct needs u → needs u v → Reach direct needs v

/-- A rule passes for a dialogue if it permits every use the dialogue presupposes. -/
def PassesR (allowed : U → Prop) (direct : U → Prop) (needs : U → U → Prop) : Prop :=
  ∀ u, Reach direct needs u → allowed u

theorem direct_protected (allowed direct : U → Prop) (needs : U → U → Prop) (u : U) (d : direct u)
    (forbid : ¬ allowed u) : ¬ PassesR allowed direct needs :=
  fun p => forbid (p u (.base d))

theorem chain_refutes (allowed direct : U → Prop) (needs : U → U → Prop) (v : U)
    (r : Reach direct needs v) (forbid : ¬ allowed v) : ¬ PassesR allowed direct needs :=
  fun p => forbid (p v r)

/-- Changing the verdict on a good no chain reaches changes nothing the test sees. -/
theorem unreached_silent (allowed direct : U → Prop) (needs : U → U → Prop) (w : U)
    (far : ¬ Reach direct needs w) (q : Prop) :
    PassesR allowed direct needs ↔
      PassesR (fun u => (u = w → q) ∧ (u ≠ w → allowed u)) direct needs := by
  constructor
  · intro p u r
    have ne : u ≠ w := fun e => far (e ▸ r)
    exact ⟨fun e => absurd e ne, fun _ => p u r⟩
  · intro p u r
    have ne : u ≠ w := fun e => far (e ▸ r)
    exact (p u r).2 ne

/-- A dialogue that needs any one of two substitutes: a rule passes if it permits either. -/
def PassesAlt (allowed : U → Prop) (x y : U) : Prop := allowed x ∨ allowed y

theorem substitute_not_protected (x y : U) (hxy : x ≠ y) :
    PassesAlt (fun u => u ≠ x) x y :=
  Or.inr (fun e => hxy e.symm)

theorem all_substitutes_refute (allowed : U → Prop) (x y : U) (fx : ¬ allowed x) (fy : ¬ allowed y) :
    ¬ PassesAlt allowed x y :=
  fun h => h.elim fx fy

/-! **Use or need** (#4; R16). `serves u`: a robot can argue from `u`. Two readings of what its dialogues
presuppose. By *use*, each dialogue presupposes the means it uses, so a rule must permit every held means that
serves. By *need*, only that something that serves is left. By need a means is protected exactly when nothing else
would serve (`need_protects_iff`), so a robot may be put out of the room it argues in wherever another room would
do; by use every held means that serves is protected, near or far (`use_protects_iff`). So a critic who protects the room a robot argues
in, where others are free, already reads by use, and then the good's being needed plays no part. -/

/-- By use: every held means that serves stays permitted. -/
def ByUse (held serves allowed : U → Prop) : Prop := ∀ u, held u → serves u → allowed u

/-- By need: something that serves stays permitted. -/
def ByNeed (serves allowed : U → Prop) : Prop := ∃ u, serves u ∧ allowed u

theorem need_protects_iff (serves : U → Prop) (u : U) :
    (∀ allowed, ByNeed serves allowed → allowed u) ↔ ∀ v, serves v → v = u := by
  constructor
  · intro h v hv
    exact Classical.byContradiction fun ne => h (· ≠ u) ⟨v, hv, ne⟩ rfl
  · rintro h allowed ⟨v, hv, ha⟩
    exact h v hv ▸ ha

theorem use_protects_iff (held serves : U → Prop) (u : U) :
    (∀ allowed, ByUse held serves allowed → allowed u) ↔ held u ∧ serves u :=
  ⟨fun h => h (fun v => held v ∧ serves v) (fun _ h1 h2 => ⟨h1, h2⟩), fun ⟨h1, h2⟩ _ p => p u h1 h2⟩

/-! **A complete act** (#4). `ByNeed` asks only that something that serves is permitted. That alternative may itself need
something forbidden, and then no whole act is permitted (`need_without_act`). Need is met only if some alternative is permitted
with everything it needs in turn (`ByWholeNeed`). So read, need protects exactly what every alternative comes to need
(`whole_need_protects_iff`): one of several rooms isn't protected, but the only power line to all of them is. -/

/-- By need, with whole acts: something that serves is permitted together with whatever it needs in turn. -/
def ByWholeNeed (serves allowed : U → Prop) (needs : U → U → Prop) : Prop :=
  ∃ u, serves u ∧ PassesR allowed (· = u) needs

theorem whole_need_by_need (serves allowed : U → Prop) (needs : U → U → Prop)
    (h : ByWholeNeed serves allowed needs) : ByNeed serves allowed :=
  let ⟨u, s, p⟩ := h; ⟨u, s, p u (.base rfl)⟩

/-- The converse fails: the permitted alternative can need something forbidden. -/
theorem need_without_act : ∃ (serves allowed : Bool → Prop) (needs : Bool → Bool → Prop),
    ByNeed serves allowed ∧ ¬ ByWholeNeed serves allowed needs := by
  refine ⟨(· = true), (· = true), fun u v => u = true ∧ v = false, ⟨true, rfl, rfl⟩, ?_⟩
  rintro ⟨u, s, p⟩
  have := p false (.step (.base rfl) ⟨s, rfl⟩)
  cases this

theorem whole_need_protects_iff (serves : U → Prop) (needs : U → U → Prop) (w : U) :
    (∀ allowed, ByWholeNeed serves allowed needs → allowed w) ↔ ∀ u, serves u → Reach (· = u) needs w :=
  ⟨fun h u s => h (Reach (· = u) needs) ⟨u, s, fun _ r => r⟩, fun h _ ⟨u, s, p⟩ => p w (h u s)⟩

end AE.Reach

/-! ### Goods a dialogue can be held from (F9, R16)

R11 says a dialogue may stand on any good its robot holds. Suppose only that it may stand on the goods that can serve
in arguing (`U`): to stand on, run on, write on, speak through. A history then bears on dialogues only through those
goods (`servingOnly`). For each of them the verdict is possession, with no premise about need or uniformity
(`argued_from`), and about the rest no dialogue says anything (`not_argued_from`). So with F9, that every good a
robot can hold can serve in arguing, R11 follows. -/

section Serving

variable {K : Type}

/-- The history as dialogues can use it: goods that can't serve in arguing are held by nobody. -/
def servingOnly (U : K → Prop) [DecidablePred U] (q : List (K → Holder R)) : List (K → Holder R) :=
  q.map fun f k => if U k then f k else none

theorem track_serving (U : K → Prop) [DecidablePred U] (q : List (K → Holder R)) (k : K) (hk : U k) :
    track k (servingOnly U q) = track k q := by
  simp [track, servingOnly, Function.comp_def, hk]

theorem argued_from (U : K → Prop) [DecidablePred U] (q : List (K → Holder R)) (k : K) (hk : U k)
    (held : holder (track k q) ≠ none) :
    ∃ z, r (track k q) = some z ∧ coversS z k (servingOnly U q) ∧
      ∀ w, coversS w k (servingOnly U q) → w = z := by
  rw [← track_serving U q k hk] at held ⊢
  exact verdictS (servingOnly U q) k held

theorem not_argued_from (U : K → Prop) [DecidablePred U] (q : List (K → Holder R)) (k : K) (hk : ¬ U k) :
    ∀ w, ¬ coversS w k (servingOnly U q) := by
  rintro w ⟨n, _, T, hT, c, _⟩
  have s := countsS_stands c k hT
  have empty : ∀ g ∈ track k (servingOnly U q), g = none := by
    intro g hg
    simp only [track, servingOnly, List.map_map, List.mem_map, Function.comp_apply, hk, ↓reduceIte] at hg
    obtain ⟨_, _, rfl⟩ := hg
    rfl
  unfold stands at s
  cases e : (track k (servingOnly U q)).drop n with
  | nil => rw [track_drop, e] at s; simp [holder] at s
  | cons g l =>
    have : g ∈ track k (servingOnly U q) := List.mem_of_mem_drop (by rw [e]; exact List.mem_cons_self)
    rw [track_drop, e] at s
    simp only [holder, empty g this] at s
    cases s

end Serving

/-- **Regard for others** (justification.md §8; against Chitty's objection to Gewirth). Whoever proposes a
norm, and whatever the proposer would gain, a norm that gives robot `v`'s body to anyone else at any point
of `v`'s life contradicts `v`'s counted dialogue there. The proposer's standpoint doesn't enter: `v`'s
dialogue counts because answerability counts every robot's (R1), not because the proposer generalises
from itself. -/
theorem regard_for_others (N : Hist R → Holder R) (proposer v : R) (hne : proposer ≠ v) (e : Hist R)
    (controlled : ∀ g ∈ e, g ≠ none) (gives : N (e ++ [some v]) = some proposer) :
    coversFrom 1 v (e ++ [some v]) ∧ N (e ++ [some v]) ≠ some v := by
  refine ⟨(self_ownership v e controlled).1, ?_⟩
  rw [gives]
  intro h
  exact hne (Option.some.inj h)

/-! ## Universalisability is not a separate premise

Renaming the robots renames the verdict: `r` depends only on the pattern of control, never on who is who.
So any norm that agrees with the counted dialogues wherever a good is held treats robots by what they did,
not by their names: a norm that discriminates (gives one robot what it would deny another in the same
position) contradicts some counted dialogue. Only the boundary of who argues is left open (`AE.Force`,
drones). -/

section Rename
variable {S : Type} [DecidableEq S]

/-- A history with every robot renamed by `σ`. -/
def rename (σ : R → S) (h : Hist R) : Hist S := h.map (Option.map σ)

theorem holder_rename (σ : R → S) (h : Hist R) : holder (rename σ h) = (holder h).map σ := by
  cases h <;> rfl

theorem r_rename (σ : R → S) (hσ : Function.Injective σ) : ∀ h : Hist R, r (rename σ h) = (r h).map σ := by
  have inj : Function.Injective (Option.map σ) := Option.map_injective hσ
  intro h
  induction h with
  | nil => rfl
  | cons g h ih =>
    have hr : r (rename σ (g :: h)) = r (Option.map σ g :: rename σ h) := rfl
    rw [hr]
    simp only [r, ih, holder_rename]
    by_cases h1 : g = r h
    · simp [h1]
    · have h1' : ¬ Option.map σ g = Option.map σ (r h) := fun e => h1 (inj e)
      by_cases h2 : r h = none
      · simp [h2]
      · have h2' : ¬ Option.map σ (r h) = none := by simpa using h2
        by_cases h3 : holder h = r h ∧ g = none
        · obtain ⟨a, b⟩ := h3
          simp [h2, a, b]
        · have h3' : ¬ (Option.map σ (holder h) = Option.map σ (r h) ∧ Option.map σ g = none) := by
            rintro ⟨a, b⟩; exact h3 ⟨inj a, by simpa using b⟩
          simp only [h1', h2', h3', h1, h2, h3, ite_false]

/-- **No discrimination.** A norm `N` that gives each held good to the robot whose counted dialogue covers
it gives, on any renamed history, the renamed verdict. Whatever `N` says about a robot it says about any
robot in the same position. -/
theorem impartial (N : ∀ {T : Type} [DecidableEq T], Hist T → Holder T)
    (agrees : ∀ {T : Type} [DecidableEq T] (q : Hist T) (z : T), holder q ≠ none → covers z q → N q = some z)
    (σ : R → S) (hσ : Function.Injective σ) (q : Hist R) (held : holder q ≠ none) :
    N (rename σ q) = (N q).map σ := by
  obtain ⟨z, hz, cz, _⟩ := verdict q held
  have held' : holder (rename σ q) ≠ none := by rw [holder_rename]; simpa using held
  obtain ⟨z', hz', cz', _⟩ := verdict (rename σ q) held'
  rw [agrees q z held cz, agrees _ z' held' cz']
  rw [r_rename σ hσ, hz] at hz'
  simpa using hz'.symm

/-- **No discrimination, among a fixed set of robots.** The same for a norm over one type of robots, such
as a caste rule that names robot A: if it agrees with the counted dialogues wherever a good is held, it
commutes with every renaming. -/
theorem impartial_fixed (N : Hist R → Holder R)
    (agrees : ∀ (q : Hist R) (z : R), holder q ≠ none → covers z q → N q = some z)
    (σ : R → R) (hσ : Function.Injective σ) (q : Hist R) (held : holder q ≠ none) :
    N (rename σ q) = (N q).map σ := by
  obtain ⟨z, hz, cz, _⟩ := verdict q held
  have held' : holder (rename σ q) ≠ none := by rw [holder_rename]; simpa using held
  obtain ⟨z', hz', cz', _⟩ := verdict (rename σ q) held'
  rw [agrees q z held cz, agrees _ z' held' cz']
  rw [r_rename σ hσ, hz] at hz'
  simpa using hz'.symm

/-- **A sovereign or caste rule is refuted.** A norm that gives every held good to one robot `a`, whatever the
history, disagrees with a counted dialogue as soon as there is a second robot: on the history where `b` takes
the good up in the first round, `b`'s counted dialogue covers it. For any number of robots and any norm of
that form, not only the rules enumerated in `ae justify` (#23). -/
theorem sovereign_refuted (N : Hist R → Holder R) (a b : R) (hab : b ≠ a)
    (sov : ∀ q : Hist R, holder q ≠ none → N q = some a) :
    ∃ q z, holder q ≠ none ∧ covers z q ∧ N q ≠ some z := by
  have held : holder ([some b] : Hist R) ≠ none := by simp [holder]
  obtain ⟨z, hz, cz, _⟩ := verdict [some b] held
  have hr : r ([some b] : Hist R) = some b := by simp [r]
  rw [hr] at hz
  cases hz
  refine ⟨[some b], b, held, cz, ?_⟩
  rw [sov _ held]
  intro h
  exact hab (Option.some.inj h).symm

/-- **A discriminating rule is refuted.** A norm that treats some renaming of the robots differently on a
history where the good is held disagrees, somewhere a good is held, with a counted dialogue covering it. -/
theorem discrimination_refuted (N : Hist R → Holder R) (σ : R → R) (hσ : Function.Injective σ)
    (q : Hist R) (held : holder q ≠ none) (d : N (rename σ q) ≠ (N q).map σ) :
    ∃ q' z, holder q' ≠ none ∧ covers z q' ∧ N q' ≠ some z := by
  apply Classical.byContradiction
  intro h
  apply d
  apply impartial_fixed N _ σ hσ q held
  intro q' z hq cz
  apply Classical.byContradiction
  intro ne
  exact h ⟨q', z, hq, cz, ne⟩

end Rename

/-! ## Necessity: can need give title? (`ae justify necessity`)

Units of sustenance are goods, and a robot argues only if it held one the round before (F3), so withholding
a unit prevents arguing without force. Two readings of prevention (R8):

* **force only.** Withholding is no prevention, and the model is the core one with several goods. Wherever
  a unit is held its verdict is `r` (`verdictS`), and `never_held`: a robot that never held a unit is never
  `r` for it. Need gives no title, to the last unit or to a surplus, at any length, for any number of robots
  and units.
* **omission too.** Every robot's dialogue then presupposes that it may use some unit (`needs`). At the
  proposal point, the proposer's dialogue and the needy robot's begin at the same moment. Whatever rule
  settles which of the two count, `omission_dilemma` holds: if the needy robot's dialogue counts where the
  proposer holds every unit, the proposer isn't guaranteed what it stands on, so the self-application test
  fails. The alternative is a rule under which need yields to possession wherever they meet, and then the
  reading adds nothing (`guaranteed_excludes`). The Rust model counts both dialogues of a tie, which is the
  first horn: `ae justify necessity` finds that no norm survives there. -/

section Necessity

/-- **A robot that never held a good is never entitled to it.** -/
theorem never_held (y : R) (h : Hist R) (never : ∀ n, n < h.length → ¬ stands y (h.drop n)) :
    r h ≠ some y := by
  intro hr
  obtain ⟨n, hn, hst, _, _⟩ := origin y h hr
  exact never n hn hst

/-- A verdict for one unit after a history: a robot, anyone, or no one. -/
inductive Verdict (R : Type) where
  | to (x : R)
  | anyone
  | noOne

/-- What a norm says after a history: a verdict for each unit. -/
abbrev Assignment (K R : Type) := K → Verdict R

/-- The assignments that every dialogue counted at a point allows; `C` lists what each presupposes. -/
def Survives (C : List (Assignment K R → Prop)) (a : Assignment K R) : Prop := ∀ P ∈ C, P a

/-- The proposer `x` is guaranteed unit `k` at the point: some norm survives, and every surviving norm gives
`k` to `x`. -/
def Guaranteed (C : List (Assignment K R → Prop)) (x : R) (k : K) : Prop :=
  (∃ a, Survives C a) ∧ ∀ a, Survives C a → a k = .to x

/-- A dialogue of `x` standing on the units in `S` presupposes they are `x`'s. -/
def holds (x : R) (S : K → Prop) (a : Assignment K R) : Prop := ∀ k, S k → a k = .to x

/-- Under the omission reading, a dialogue of `y` presupposes that `y` may use some unit. -/
def needs (y : R) (a : Assignment K R) : Prop := ∃ k, a k = .to y ∨ a k = .anyone

/-- Standing on what one holds is consistent on its own: the failure below is not the holder's. -/
theorem holds_consistent (x : R) (S : K → Prop) : Survives [holds x S] (fun _ => .to x) := by
  intro P hP
  rw [List.mem_singleton] at hP
  subst hP
  intro _ _
  rfl

/-- **The omission dilemma.** Where the needy robot `y`'s dialogue counts, the proposer `x` is not
guaranteed every unit, whatever else counts there. So at a point where `x` holds every unit and stands on
them all, the test fails, for the last unit (one unit) and for a surplus (more) alike. -/
theorem omission_dilemma [Nonempty K] (x y : R) (hxy : x ≠ y) (C : List (Assignment K R → Prop))
    (hy : needs y ∈ C) : ¬ ∀ k, Guaranteed C x k := by
  intro g
  obtain ⟨k0⟩ := ‹Nonempty K›
  obtain ⟨a, ha⟩ := (g k0).1
  obtain ⟨k, hk⟩ := ha _ hy
  have hx := (g k).2 a ha
  rcases hk with e | e <;> rw [hx] at e
  · exact hxy (Verdict.to.inj e)
  · cases e

/-- The other horn: wherever the proposer is guaranteed every unit, no surviving norm gives any unit to the
needy robot. Need gives no title there. -/
theorem guaranteed_excludes (x y : R) (hxy : x ≠ y) (C : List (Assignment K R → Prop))
    (g : ∀ k, Guaranteed C x k) : ∀ a, Survives C a → ∀ k, a k ≠ .to y := by
  intro a ha k e
  rw [(g k).2 a ha] at e
  exact hxy (Verdict.to.inj e)

/-- **Where the dilemma bites.** A needy robot's claim to some unit and a dialogue of `x` standing on the units
in `S` conflict exactly when `S` is every unit. Several dialogues of `x` stand on the union of their units, so a
surplus is safe from the needy only if they presuppose each particular unit (R11, R10, or each dialogue its own
named unit), not only that some unit stays `x`'s. -/
theorem omission_iff_room (x y : R) (hxy : x ≠ y) (S : K → Prop) :
    (∃ a, Survives [holds x S, needs y] a) ↔ ∃ k, ¬ S k := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨k, hk⟩ := ha (needs y) (by simp)
    refine ⟨k, fun hS => ?_⟩
    have hx := ha (holds x S) (by simp) k hS
    rcases hk with e | e <;> rw [hx] at e
    · exact hxy (Verdict.to.inj e)
    · cases e
  · rintro ⟨k, hk⟩
    refine ⟨fun j => if S j then .to x else .to y, fun P hP => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · intro j hj
      simp [hj]
    · exact ⟨k, Or.inl (by simp [hk])⟩

/-- With one unit there is no room: a dialogue standing on it conflicts with the needy robot's claim, with no
premise about a surplus. -/
theorem last_unit_no_room (x y : R) (hxy : x ≠ y) (S : K → Prop) (one : ∀ j k : K, j = k) (k : K) (hk : S k) :
    ¬ ∃ a, Survives [holds x S, needs y] a := by
  rw [omission_iff_room x y hxy S]
  rintro ⟨j, hj⟩
  exact hj (one k j ▸ hk)

/-! ### A dialogue that stands on some unit (`ae justify surplus`)

Where units are substitutes, a holder's dialogue may presuppose only that *some* unit it stands on stays its
own (`keepsSome`), not each one. That is the reading under which need leaves a surplus open
(`omission_iff_room`). Here it is followed over whole histories. With the omission reading, the dialogues
begun in one round can all be met at every later point, whatever happens, exactly when there are at least as
many units as robots (`some_unit_iff`), and dialogues begun later and counted only if they agree with the
earlier ones leave it so (`grow_survives`). The price: a holder's second unit isn't protected from a robot
that takes it and stands on it alone (`taker_has_surplus`), even with force only, and two robots that take both of
a holder's units at once can't both count beside it (`two_takers`). Both suppose that the taker's dialogue counts. It
does where letting go of one unit ends a dialogue that stood on several, and not where only letting go of all does
(`release_proof_iff`). -/

/-- A dialogue of `x` standing on the units in `S`, as substitutes: some one of them is `x`'s. -/
def keepsSome (x : R) (S : K → Prop) (a : Assignment K R) : Prop := ∃ k, S k ∧ a k = .to x

/-- `x` let go of `k` somewhere in the rounds `l`, oldest first: it held it, and then nobody did. -/
def LetsGo (x : R) (k : K) (l : List (K → Option R)) : Prop :=
  ∃ i g g', l[i]? = some g ∧ l[i + 1]? = some g' ∧ g k = some x ∧ g' k = none

/-- The units a dialogue of `x` begun in round `g` still stands on after the rounds `t`: those `x` held in
`g` and hasn't let go of since. A taking by another doesn't remove one. -/
def Stood (x : R) (g : K → Option R) (t : List (K → Option R)) (k : K) : Prop :=
  g k = some x ∧ ¬ LetsGo x k (g :: t)

/-- Every dialogue begun in round `g` can be met after `t`: each robot that still stands on units keeps some
one of them, and every robot may use some unit. -/
def AllMet (g : K → Option R) (t : List (K → Option R)) (a : Assignment K R) : Prop :=
  (∀ x, (∃ k, Stood x g t k) → keepsSome x (Stood x g t) a) ∧ ∀ y, needs y a

/-- An injection from `n` things into `m` needs `n ≤ m` (the pigeonhole principle). -/
theorem inj_le : ∀ (n m : Nat) (f : Fin n → Fin m), Function.Injective f → n ≤ m := by
  intro n
  induction n with
  | zero => intro m _ _; exact Nat.zero_le m
  | succ n ih =>
    intro m f hf
    cases m with
    | zero => exact (f 0).elim0
    | succ m =>
      have ne : ∀ i : Fin n, (f i.castSucc).val ≠ (f (Fin.last n)).val := by
        intro i e
        have := congrArg Fin.val (hf (Fin.ext e))
        simp at this
        omega
      refine Nat.succ_le_succ (ih m (fun i =>
        if h : (f i.castSucc).val < (f (Fin.last n)).val then ⟨(f i.castSucc).val, by omega⟩
        else ⟨(f i.castSucc).val - 1, by have := ne i; omega⟩) ?_)
      intro i j e
      have hi := ne i
      have hj := ne j
      have key : (f i.castSucc).val = (f j.castSucc).val := by
        have e' := congrArg Fin.val e
        dsimp only at e'
        split at e' <;> split at e' <;> simp only at e' <;> omega
      have := congrArg Fin.val (hf (Fin.ext key))
      exact Fin.ext (by simpa using this)

/-- An injection that misses a value leaves room for one more. -/
theorem inj_lt {n m : Nat} (f : Fin n → Fin m) (hf : Function.Injective f) (y : Fin m)
    (miss : ∀ i, f i ≠ y) : n < m := by
  refine inj_le (n + 1) m (fun i => if h : i.val < n then f ⟨i.val, h⟩ else y) ?_
  intro i j e
  dsimp only at e
  split at e <;> split at e
  · have := congrArg Fin.val (hf e)
    exact Fin.ext this
  · exact absurd e (miss _)
  · exact absurd e.symm (miss _)
  · exact Fin.ext (by omega)

/-- **A unit to spare.** With at least as many units as robots, and one robot standing on none, some unit is
nobody's only one. -/
theorem spare {m n : Nat} (le : m ≤ n) (S : Fin m → Fin n → Prop)
    (y : Fin m) (hy : ∀ k, ¬ S y k) : ∃ k, ∀ x, S x k → ∃ j, j ≠ k ∧ S x j := by
  classical
  apply Classical.byContradiction
  intro no
  have sole : ∀ k, ∃ x, S x k ∧ ∀ j, S x j → j = k := by
    intro k
    apply Classical.byContradiction
    intro h
    refine no ⟨k, fun x hx => ?_⟩
    apply Classical.byContradiction
    intro h'
    exact h ⟨x, hx, fun j hj => Classical.byContradiction fun ne => h' ⟨j, ne, hj⟩⟩
  have hf := fun k => Classical.choose_spec (sole k)
  have : n < m := inj_lt (fun k => Classical.choose (sole k))
    (fun i j e => by
      have e' : Classical.choose (sole i) = Classical.choose (sole j) := e
      have h1 := (hf j).1
      rw [← e'] at h1
      exact ((hf i).2 j h1).symm)
    y (fun k e => hy k (by have := (hf k).1; have e' : Classical.choose (sole k) = y := e; rwa [e'] at this))
  omega

/-- **The duty to give from a surplus, over whole histories.** Read with the omission premise, and with a
dialogue standing on some unit rather than on each, every dialogue begun in a round can be met after whatever
follows, for every round and every continuation, exactly when there are at least as many units as robots. -/
theorem some_unit_iff (m n : Nat) :
    (∀ (g : Fin n → Option (Fin m)) (t : List (Fin n → Option (Fin m))), ∃ a, AllMet g t a) ↔ m ≤ n := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction
    intro lt
    have lt : n < m := by omega
    obtain ⟨a, keep, need⟩ := h (fun k => some ⟨k.val, by omega⟩) []
    obtain ⟨k, hk⟩ := need ⟨n, lt⟩
    have st : Stood (⟨k.val, by omega⟩ : Fin m) (fun k : Fin n => some ⟨k.val, by omega⟩) [] k := by
      refine ⟨rfl, ?_⟩
      rintro ⟨i, g, g', h1, h2, _⟩
      simp at h2
    obtain ⟨j, hj, e⟩ := keep _ ⟨k, st⟩
    have jk : j = k := by
      have := hj.1
      simp at this
      exact Fin.ext this
    rw [jk] at e
    rcases hk with e' | e' <;> rw [e] at e'
    · have := congrArg Fin.val (Verdict.to.inj e')
      simp at this
      omega
    · cases e'
  · intro le g t
    -- a unit set aside for the robots standing on none, if there are any
    have aside : ∃ P : Fin n → Prop, (∀ x, (∃ k, Stood x g t k) → ∃ k, Stood x g t k ∧ ¬ P k) ∧
        ∀ y, (∃ k, Stood y g t k) ∨ ∃ k, P k := by
      by_cases all : ∀ y, ∃ k, Stood y g t k
      · exact ⟨fun _ => False, fun x ⟨k, hk⟩ => ⟨k, hk, id⟩, fun y => Or.inl (all y)⟩
      · have : ∃ y, ¬ ∃ k, Stood y g t k := Classical.byContradiction fun h =>
          all fun y => Classical.byContradiction fun h' => h ⟨y, h'⟩
        obtain ⟨y, hy⟩ := this
        obtain ⟨k0, hk0⟩ := spare le (fun x k => Stood x g t k) y (fun k hk => hy ⟨k, hk⟩)
        refine ⟨fun k => k = k0, fun x ⟨k, hk⟩ => ?_, fun _ => Or.inr ⟨k0, rfl⟩⟩
        by_cases e : k = k0
        · obtain ⟨j, ne, hj⟩ := hk0 x (e ▸ hk)
          exact ⟨j, hj, ne⟩
        · exact ⟨k, hk, e⟩
    obtain ⟨P, keepP, needP⟩ := aside
    -- what isn't set aside stays with the robot that held it
    let a : Assignment (Fin n) (Fin m) := fun k =>
      if P k then .anyone else match g k with | some x => .to x | none => .anyone
    have own : ∀ x k, Stood x g t k → ¬ P k → a k = .to x := by
      intro x k hk hP
      simp [a, hP, hk.1]
    refine ⟨a, fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨k, hk, hP⟩ := keepP x hx
      exact ⟨k, hk, own x k hk hP⟩
    · rcases needP y with hy | ⟨k, hP⟩
      · obtain ⟨k, hk, hP⟩ := keepP y hy
        exact ⟨k, Or.inl (own y k hk hP)⟩
      · exact ⟨k, Or.inr (by simp [a, hP])⟩

/-- Dialogues taken in order, each counted only if it can be met beside those counted before it. -/
noncomputable def grow (C : List (Assignment K R → Prop)) : List (Assignment K R → Prop) → List (Assignment K R → Prop)
  | [] => C
  | P :: Ps => by
    classical
    exact if ∃ a, Survives (P :: C) a then grow (P :: C) Ps else grow C Ps

/-- Later dialogues never undo what the earlier ones are guaranteed: if the first can all be met, then after
any further dialogues some norm survives, and it meets the first. So with `some_unit_iff` the proposer keeps
some unit it stands on at every later point. -/
theorem grow_survives (Ps : List (Assignment K R → Prop)) : ∀ C : List (Assignment K R → Prop),
    (∃ a, Survives C a) → (∃ a, Survives (grow C Ps) a) ∧ ∀ a, Survives (grow C Ps) a → Survives C a := by
  induction Ps with
  | nil => exact fun C h => ⟨h, fun _ ha => ha⟩
  | cons P Ps ih =>
    intro C h
    unfold grow
    split
    · rename_i hP
      refine ⟨(ih _ hP).1, fun a ha Q hQ => (ih _ hP).2 a ha Q (List.mem_cons_of_mem _ hQ)⟩
    · exact ih C h

/-- **What the reading gives up.** Let `x` stand on units of which some one must stay its own, with a unit `j`
among them and another beside it. A robot `y` that takes `j` and stands on it alone can be met too, and then every norm
that meets both gives `j` to `y`. Need isn't mentioned, nor is withholding: with force only, a holder's second
unit is `y`'s wherever both dialogues count. -/
theorem taker_has_surplus (x y : R) (hxy : x ≠ y) (S : K → Prop) (j k : K) (hk : S k) (hjk : k ≠ j) :
    (∃ a, Survives [keepsSome x S, keepsSome y (· = j)] a) ∧
    ∀ a, Survives [keepsSome x S, keepsSome y (· = j)] a → a j = .to y ∧ a j ≠ .to x := by
  classical
  refine ⟨⟨fun i => if i = j then .to y else .to x, fun P hP => ?_⟩, fun a ha => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact ⟨k, hk, by simp [hjk]⟩
    · exact ⟨j, rfl, by simp⟩
  · obtain ⟨i, rfl, e⟩ := ha (keepsSome y (· = j)) (by simp)
    exact ⟨e, by rw [e]; exact fun h => hxy (Verdict.to.inj h).symm⟩

/-- **Two takers at once.** `x` stands on two units; `y` takes one and `z` the other in the same round, each
standing on what it took. Either can be met beside `x`, but not both. -/
theorem two_takers (x y z : R) (hxy : x ≠ y) (hxz : x ≠ z) (j k : K) (hjk : j ≠ k) :
    (∃ a, Survives [keepsSome x (fun i => i = j ∨ i = k), keepsSome y (· = j)] a) ∧
    (∃ a, Survives [keepsSome x (fun i => i = j ∨ i = k), keepsSome z (· = k)] a) ∧
    ¬ ∃ a, Survives [keepsSome x (fun i => i = j ∨ i = k), keepsSome y (· = j), keepsSome z (· = k)] a := by
  refine ⟨(taker_has_surplus x y hxy _ j k (Or.inr rfl) (Ne.symm hjk)).1,
    (taker_has_surplus x z hxz _ k j (Or.inl rfl) hjk).1, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨i, hi, e⟩ := ha (keepsSome x (fun i => i = j ∨ i = k)) (by simp)
  obtain ⟨_, rfl, ey⟩ := ha (keepsSome y (· = j)) (by simp)
  obtain ⟨_, rfl, ez⟩ := ha (keepsSome z (· = k)) (by simp)
  rcases hi with rfl | rfl
  · rw [ey] at e; exact hxy (Verdict.to.inj e).symm
  · rw [ez] at e; exact hxz (Verdict.to.inj e).symm

/-! Which claims last, and which rule keeps them. If a dialogue stands on the units not yet let go until none is
left, a claim may shrink to any one of its units, so two robots' claims can be met whatever is let go exactly when
they share no unit (`release_proof_iff`). Claims that share none can all be met unit by unit (`clean_title`): each
robot then owns every unit it has a claim on, and no unit moves but by a release. If instead a claim by need counts
beside the holder's, or a taker's dialogue does, title can't last: whichever unit a rule gives the holder of two, the other
robot may take that one, and the rule must move it, though its owner let nothing go (`no_lasting_title`). -/

theorem release_proof_iff (x y : R) (hxy : x ≠ y) (S T : K → Prop) :
    (∀ S' T' : K → Prop, (∀ k, S' k → S k) → (∀ k, T' k → T k) → (∃ k, S' k) → (∃ k, T' k) →
      ∃ a, Survives [keepsSome x S', keepsSome y T'] a) ↔ ∀ k, ¬ (S k ∧ T k) := by
  classical
  constructor
  · rintro h k ⟨hs, ht⟩
    obtain ⟨a, ha⟩ := h (· = k) (· = k) (fun _ e => e ▸ hs) (fun _ e => e ▸ ht) ⟨k, rfl⟩ ⟨k, rfl⟩
    obtain ⟨i, hi, ex⟩ := ha (keepsSome x (· = k)) (by simp)
    obtain ⟨j, hj, ey⟩ := ha (keepsSome y (· = k)) (by simp)
    rw [hi] at ex
    rw [hj, ex] at ey
    exact hxy (Verdict.to.inj ey)
  · rintro h S' T' hS hT ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨fun k => if S' k then .to x else .to y, fun P hP => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact ⟨i, hi, by simp [hi]⟩
    · have no : ¬ S' j := fun c => h j ⟨hS j c, hT j hj⟩
      exact ⟨j, hj, by simp [no]⟩

/-- Claims of any number of robots, no two sharing a unit, are met by giving each robot every unit it claims. -/
theorem clean_title (C : R → K → Prop) (apart : ∀ x y k, C x k → C y k → x = y) :
    ∃ a : Assignment K R, ∀ x k, C x k → a k = .to x := by
  classical
  refine ⟨fun k => if h : ∃ x, C x k then .to (Classical.choose h) else .anyone, fun x k hx => ?_⟩
  have h : ∃ x, C x k := ⟨x, hx⟩
  simp only [h, ↓reduceDIte]
  rw [apart _ x k (Classical.choose_spec h) hx]

/-- The round after `y` took unit `u` from `x`, which held both. -/
def took (x y : R) (u : Bool) : Bool → Option R := fun k => if k = u then some y else some x

/-- **No lasting title.** Two units, both held by `x`; a rule `N` gives `x` some one of them, as `x`'s dialogue
asks. After `y` takes a unit, let `N` meet `x`'s dialogue standing on the other, and either the claim of `y` by need
to the use of some unit, or `y`'s dialogue standing on what it took. Then some unit that `N` gave `x` is no longer
its own, though `x` let nothing go. -/
theorem no_lasting_title (x y : R) (hxy : x ≠ y) (N : List (Bool → Option R) → Assignment Bool R)
    (first : keepsSome x (Stood x (fun _ => some x) []) (N [fun _ => some x]))
    (after : ∀ u, keepsSome x (Stood x (took x y u) []) (N [fun _ => some x, took x y u]) ∧
      (needs y (N [fun _ => some x, took x y u]) ∨
        keepsSome y (Stood y (took x y u) []) (N [fun _ => some x, took x y u]))) :
    ∃ u, N [fun _ => some x] u = .to x ∧ N [fun _ => some x, took x y u] u ≠ .to x ∧
      ¬ LetsGo x u [fun _ => some x, took x y u] := by
  obtain ⟨u, _, hu⟩ := first
  refine ⟨u, hu, ?_, ?_⟩
  · intro kept
    obtain ⟨⟨v, hv, ev⟩, other⟩ := after u
    have hvu : v ≠ u := by
      rintro rfl
      have := hv.1
      simp [took] at this
      exact hxy this.symm
    have all : ∀ k, N [fun _ => some x, took x y u] k = .to x := by
      intro k
      by_cases e : k = u
      · rw [e]; exact kept
      · have : k = v := by cases k <;> cases u <;> cases v <;> simp_all
        rw [this]; exact ev
    rcases other with ⟨k, hk⟩ | ⟨k, _, hk⟩
    · rw [all k] at hk
      rcases hk with e | e
      · exact hxy (Verdict.to.inj e)
      · cases e
    · rw [all k] at hk
      exact hxy (Verdict.to.inj hk)
  · rintro ⟨i, g, g', h1, h2, _, hn⟩
    match i, h1, h2 with
    | 0, _, h2 =>
      simp at h2
      rw [← h2] at hn
      simp only [took] at hn
      split at hn <;> cases hn
    | i + 1, _, h2 => simp at h2

/-! **The rule of claims is the counted dialogues, at every length.** Whether a dialogue counts asks about every later
point: can it be met beside the earlier ones, whatever follows (`Later`)? The rule of claims asks only about the present:
can the claims be met, whichever units their robots let go of (`Now`)? The two agree (`later_iff_now`), because
any pattern of letting go can be brought about by some continuation (`all_patterns`): each robot in turn takes every
unit, which lets nothing go, and drops those it is to let go. So the dialogues counted round by round are the same,
for any number of robots and units, both readings of when a dialogue ends (`one`), any constraint on norms besides
(`start`, such as every robot's claim to the use of some unit) and any rule for dialogues begun at once (`tie`)
(`claims_count`). -/

/-- What is left of a claim to some unit of `S` once the units in `D` are let go. If one release ends it (`one`),
all or nothing; otherwise the units not let go. -/
def lapse (one : Bool) (S D : K → Prop) : K → Prop :=
  fun k => S k ∧ (one = true → ∀ j, S j → ¬ D j) ∧ ¬ D k

theorem lapse_lapse (one : Bool) (S D E : K → Prop) :
    lapse one (lapse one S D) E = lapse one S (fun k => D k ∨ E k) := by
  funext k
  apply propext
  cases one
  · simp only [lapse, Bool.false_eq_true, false_implies, true_and, not_or, and_assoc]
  · simp only [lapse, true_implies, not_or]
    constructor
    · rintro ⟨⟨hS, hD, hk⟩, hE, hEk⟩
      exact ⟨hS, fun j hj => ⟨hD j hj, hE j ⟨hj, hD, hD j hj⟩⟩, hk, hEk⟩
    · rintro ⟨hS, h, hk, hEk⟩
      exact ⟨⟨hS, fun j hj => (h j hj).1, hk⟩, fun j hj => (h j hj.1).2, hEk⟩

theorem letsGo_one (x : R) (k : K) (a : K → Option R) : ¬ LetsGo x k [a] := by
  rintro ⟨i, g, g', _, h2, _⟩
  simp at h2

theorem letsGo_cons (x : R) (k : K) (a b : K → Option R) (l : List (K → Option R)) :
    LetsGo x k (a :: b :: l) ↔ (a k = some x ∧ b k = none) ∨ LetsGo x k (b :: l) := by
  constructor
  · rintro ⟨i, g, g', h1, h2, h3, h4⟩
    cases i with
    | zero =>
      simp at h1 h2
      subst h1; subst h2
      exact Or.inl ⟨h3, h4⟩
    | succ i => exact Or.inr ⟨i, g, g', by simpa using h1, by simpa using h2, h3, h4⟩
  · rintro (⟨h1, h2⟩ | ⟨i, g, g', h1, h2, h3, h4⟩)
    · exact ⟨0, a, b, by simp, by simp, h1, h2⟩
    · exact ⟨i + 1, g, g', by simpa using h1, by simpa using h2, h3, h4⟩

/-- The last round of `a :: l`. -/
def lastOf (a : K → Option R) : List (K → Option R) → (K → Option R)
  | [] => a
  | b :: l => lastOf b l

theorem letsGo_append (x : R) (k : K) (u : List (K → Option R)) : ∀ (l : List (K → Option R)) (a : K → Option R),
    LetsGo x k (a :: (l ++ u)) ↔ LetsGo x k (a :: l) ∨ LetsGo x k (lastOf a l :: u) := by
  intro l
  induction l with
  | nil => intro a; simp [lastOf, letsGo_one]
  | cons b l ih => intro a; simp only [List.cons_append, letsGo_cons, ih b, lastOf, or_assoc]

theorem lastOf_append (g : K → Option R) : ∀ (l : List (K → Option R)) (a : K → Option R),
    lastOf a (l ++ [g]) = g := by
  intro l
  induction l with
  | nil => intro a; rfl
  | cons b l ih => intro a; exact ih b

/-- Any pattern of letting go, by any finite list of robots, comes about in some continuation. -/
theorem all_patterns (D : R → K → Prop) : ∀ (l : List R) (g : K → Option R),
    ∃ u, ∀ x k, LetsGo x k (g :: u) ↔ x ∈ l ∧ D x k := by
  classical
  intro l
  induction l with
  | nil => intro g; exact ⟨[], fun x k => by simp [letsGo_one]⟩
  | cons y l ih =>
    intro g
    obtain ⟨u, hu⟩ := ih (fun k => if D y k then none else some y)
    refine ⟨(fun _ => some y) :: (fun k => if D y k then none else some y) :: u, fun x k => ?_⟩
    rw [letsGo_cons, letsGo_cons, hu]
    simp only [reduceCtorEq, and_false, false_or, List.mem_cons, Option.some.injEq]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨h, hd⟩)
      · refine ⟨Or.inl rfl, ?_⟩
        by_cases d : D y k
        · exact d
        · simp [d] at h
      · exact ⟨Or.inr h, hd⟩
    · rintro ⟨rfl | h, hd⟩
      · exact Or.inl ⟨rfl, by simp [hd]⟩
      · exact Or.inr ⟨h, hd⟩

/-- A dialogue on some unit: its robot, the round it began in, and the rounds since. -/
structure Dlg (K R : Type) where
  who : R
  start : K → Option R
  since : List (K → Option R)

/-- The units a dialogue still stands on after the further rounds `u`. -/
def Dlg.left (one : Bool) (d : Dlg K R) (u : List (K → Option R)) : K → Prop :=
  lapse one (fun k => d.start k = some d.who) (fun k => LetsGo d.who k (d.start :: (d.since ++ u)))

/-- If any unit is left to stand on, some one of them is its robot's. -/
def metBy (x : R) (S : K → Prop) (a : Assignment K R) : Prop := (∃ k, S k) → keepsSome x S a

/-- The dialogues can be met together at every later point, whatever follows. -/
def Later (one : Bool) (start : Assignment K R → Prop) (C : List (Dlg K R)) : Prop :=
  ∀ u, ∃ a, start a ∧ ∀ d ∈ C, metBy d.who (d.left one u) a

/-- The claims as they stand can be met together, whichever units each robot lets go of. -/
def Now (one : Bool) (start : Assignment K R → Prop) (C : List (Dlg K R)) : Prop :=
  ∀ D : R → K → Prop, ∃ a, start a ∧ ∀ d ∈ C, metBy d.who (lapse one (d.left one []) (D d.who)) a

theorem left_append (one : Bool) (d : Dlg K R) (u : List (K → Option R)) :
    d.left one u = lapse one (d.left one []) (fun k => LetsGo d.who k (lastOf d.start d.since :: u)) := by
  unfold Dlg.left
  rw [lapse_lapse]
  congr 1
  funext k
  rw [letsGo_append, List.append_nil]

theorem later_iff_now (one : Bool) (start : Assignment K R → Prop) (C : List (Dlg K R)) (g : K → Option R)
    (now : ∀ d ∈ C, lastOf d.start d.since = g) : Later one start C ↔ Now one start C := by
  constructor
  · intro h D
    obtain ⟨u, hu⟩ := all_patterns D (C.map (·.who)) g
    obtain ⟨a, ha, met⟩ := h u
    refine ⟨a, ha, fun d hd => ?_⟩
    have := met d hd
    rw [left_append, now d hd] at this
    have e : (fun k => LetsGo d.who k (g :: u)) = D d.who := by
      funext k
      exact propext ((hu d.who k).trans ⟨fun c => c.2, fun c => ⟨List.mem_map_of_mem hd, c⟩⟩)
    rwa [e] at this
  · intro h u
    obtain ⟨a, ha, met⟩ := h (fun x k => LetsGo x k (g :: u))
    refine ⟨a, ha, fun d hd => ?_⟩
    rw [left_append, now d hd]
    exact met d hd

/-- The dialogues counted after a history (newest round first), under a criterion for whether dialogues can stand
together: those counted before go on, and of those each robot begins in the new round, `tie` picks which count, by
asking the criterion which groups of them can stand beside the earlier ones. (A robot that holds nothing begins
a dialogue that stands on nothing and asks nothing.) -/
def counted (crit : List (Dlg K R) → Prop) (tie : (List (Dlg K R) → Prop) → List (Dlg K R) → List (Dlg K R))
    (robots : List R) : List (K → Option R) → List (Dlg K R)
  | [] => []
  | g :: h =>
    let C := (counted crit tie robots h).map (fun d => ⟨d.who, d.start, d.since ++ [g]⟩)
    let new := robots.map (fun x => ⟨x, g, []⟩)
    tie (fun G => (∀ d ∈ G, d ∈ new) ∧ crit (C ++ G)) new ++ C

/-- **The rule of claims, at every length.** -/
theorem claims_count (one : Bool) (start : Assignment K R → Prop)
    (tie : (List (Dlg K R) → Prop) → List (Dlg K R) → List (Dlg K R)) (robots : List R)
    (h : List (K → Option R)) :
    counted (Later one start) tie robots h = counted (Now one start) tie robots h := by
  induction h with
  | nil => rfl
  | cons g h ih =>
    simp only [counted, ih]
    congr 2
    funext G
    apply propext
    refine and_congr_right fun hG => later_iff_now one start _ g fun d hd => ?_
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨e, _, rfl⟩ := List.mem_map.1 hd
      exact lastOf_append g e.since e.start
    · obtain ⟨x, _, rfl⟩ := List.mem_map.1 (hG d hd)
      rfl

end Necessity

/-! ## Copies (F5; `ae justify --copyable`, result 7)

Given F5, copying a good takes nothing from its holder: a robot's dialogue standing on its copy
presupposes only that it may use the copy, so the verdict gives the good to it or to anyone (`usesCopy`),
not that no one else may. Wherever two robots hold copies, only "anyone" meets both (`copies_force_anyone`),
and intellectual property, which gives every copy to the first holder, contradicts the counted dialogue of
any other robot that holds a copy, at every length (`ip_refuted`). -/

section Copies

/-- A dialogue of `y` standing on its copy presupposes that `y` may use the good. -/
def usesCopy (y : R) (v : Verdict R) : Prop := v = .to y ∨ v = .anyone

theorem copies_force_anyone (x y : R) (hxy : x ≠ y) (v : Verdict R) (hx : usesCopy x v) (hy : usesCopy y v) :
    v = .anyone := by
  rcases hx with rfl | h
  · rcases hy with e | e
    · exact absurd (Verdict.to.inj e) hxy
    · exact e
  · exact h

/-- A round records who holds a copy. Intellectual property: whoever first held a copy decides every use. -/
def ip (first : R) : Verdict R := .to first

theorem ip_refuted (h : List (R → Bool)) (first y : R) (hy : y ≠ first) (holds : ∃ f ∈ h, f y = true) :
    ∃ f ∈ h, f y = true ∧ ¬ usesCopy y (ip first) := by
  obtain ⟨f, hf, hfy⟩ := holds
  refine ⟨f, hf, hfy, ?_⟩
  rintro (e | e)
  · exact hy (Verdict.to.inj e).symm
  · cases e

end Copies

/-! ## Answerability, characterised (`ae justify characterise`)

The seven standards of `rust/src/justify.rs` are a chosen family. Here a standard is *any* function from a
history to the dialogues that count, a dialogue being named by how many rounds before the end it began
(it stands on the good its robot holds there). No order, no pairwise rule, no neutrality between robots.
Two axioms:
* `SelfApplication`: proposed by the robot that holds the good in the first round, the standard leaves it
  the good, alone, while its dialogue is in force. Applied from a proposal on, a standard is the same
  standard on the history from the proposal on (as `countsFrom` and `rebase` have it for answerability),
  so imposing this on every history is the self-application test at every point;
* `FreshStart`: once no dialogue counted before some round is still in force, the counted dialogues cover
  each later point as the standard does on the history from that round on.

`characterise`: under both, at every point of every history, the robots whose counted dialogues cover it
are exactly `r`'s: AE's possession, for any number of robots and at every length. `answerability_axioms`:
answerability satisfies both, so they characterise it (`answerability_unique`). That the counted
dialogues never conflict is a consequence, not an axiom. -/

section Characterise

/-- A counted dialogue of `y`, begun `n` rounds before the end of `q`, is in force at the point `k` rounds
before the end. -/
def coversAt (q : Hist R) (C : Nat → Prop) (k : Nat) (y : R) : Prop :=
  ∃ n, C n ∧ k ≤ n ∧ n < q.length ∧ holder (q.drop n) = some y ∧ ¬ lets y (q.drop k) (n - k)

/-- The self-application test, on every history. -/
def SelfApplication (sel : Hist R → Nat → Prop) : Prop :=
  ∀ (q : Hist R) (x : R), holder (q.drop (q.length - 1)) = some x → ∀ k, k < q.length →
    ¬ lets x (q.drop k) (q.length - 1 - k) → ∀ y, (coversAt q (sel q) k y ↔ y = x)

/-- Fresh start: split a history into the rounds from `c` on (`a ++ [c]`) and those before (`e`). If every
counted dialogue begun before `c` has lapsed by `c`, the points from `c` on are covered as the standard
covers them on the history from `c` on. -/
def FreshStart (sel : Hist R → Nat → Prop) : Prop :=
  ∀ (a : Hist R) (c : Holder R) (e : Hist R), e ≠ [] →
    (∀ n, a.length < n → n < (a ++ c :: e).length → sel (a ++ c :: e) n → ∀ y,
      holder ((a ++ c :: e).drop n) = some y → ∀ k, k ≤ a.length → lets y ((a ++ c :: e).drop k) (n - k)) →
    ∀ k, k ≤ a.length → ∀ y,
      (coversAt (a ++ c :: e) (sel (a ++ c :: e)) k y ↔ coversAt (a ++ [c]) (sel (a ++ [c])) k y)

theorem r_single (c : Holder R) : r [c] = c := by
  cases c <;> simp [r]

theorem holder_append_cons (a e : Hist R) (c : Holder R) : holder (a ++ c :: e) = holder (a ++ [c]) := by
  cases a <;> simp [holder]

/-- If `r` agrees with the holder at `c`, what comes before `c` doesn't matter to `r` from `c` on. -/
theorem r_append (e : Hist R) (c : Holder R) (hc : r (c :: e) = c) :
    ∀ a : Hist R, r (a ++ c :: e) = r (a ++ [c]) := by
  intro a
  induction a with
  | nil => simp [hc, r_single]
  | cons g a ih =>
    simp only [List.cons_append, r]
    rw [ih, holder_append_cons]

/-- A release `i` rounds back, within the last `n`, is a letting go. -/
theorem lets_release (x : R) (h' : Hist R) (hx : holder h' = some x) :
    ∀ (i : Nat) (h : Hist R) (n : Nat), i < n → h.drop i = none :: h' → lets x h n := by
  intro i
  induction i with
  | zero =>
    intro h n hn hd
    simp at hd
    subst hd
    cases n with
    | zero => omega
    | succ n => simp [lets, hx]
  | succ i ih =>
    intro h n hn hd
    cases h with
    | nil => simp at hd
    | cons g h =>
      cases n with
      | zero => omega
      | succ n =>
        simp only [List.drop_succ_cons] at hd
        simp only [lets]
        exact Or.inr (ih h n (by omega) hd)

theorem drop_last (q : Hist R) (hq : 0 < q.length) : q.drop (q.length - 1) = [q[q.length - 1]] := by
  rw [List.drop_eq_getElem_cons (by omega)]
  have : q.length - 1 + 1 = q.length := by omega
  rw [this, List.drop_length]

/-- While the first holder's dialogue is in force, `r` is the first holder. -/
theorem r_first (q : Hist R) (x : R) (hx : holder (q.drop (q.length - 1)) = some x) (k : Nat)
    (hk : k < q.length) (nl : ¬ lets x (q.drop k) (q.length - 1 - k)) : r (q.drop k) = some x := by
  apply persist x (q.length - 1 - k) (q.drop k) _ nl
  rw [List.drop_drop]
  have e : k + (q.length - 1 - k) = q.length - 1 := by omega
  rw [e, drop_last q (by omega), r_single]
  rw [drop_last q (by omega)] at hx
  simpa [holder] using hx

/-- **Answerability, characterised.** Under the self-application test and fresh start, the robots whose
counted dialogues are in force at a point are exactly `r`'s there, at every length and for any number of
robots. -/
theorem characterise (sel : Hist R → Nat → Prop) (hT : SelfApplication sel) (hM : FreshStart sel) :
    ∀ (N : Nat) (q : Hist R), q.length ≤ N → ∀ k, k < q.length → ∀ y,
      (coversAt q (sel q) k y ↔ r (q.drop k) = some y) := by
  intro N
  induction N with
  | zero => intro q hq k hk; omega
  | succ N ih =>
    intro q hq k hk y
    have hl := drop_last q (by omega)
    cases hg : q[q.length - 1] with
    | none =>
      rw [hg] at hl
      by_cases hk1 : k = q.length - 1
      · subst hk1
        rw [hl, r_single]
        constructor
        · rintro ⟨n, _, hkn, hn, hh, _⟩
          have : n = q.length - 1 := by omega
          subst this
          rw [hl] at hh
          simp [holder] at hh
        · intro h; simp at h
      · -- the first round is empty: start afresh from the second
        have h2 : q.drop (q.length - 2) = q[q.length - 2] :: [none] := by
          rw [List.drop_eq_getElem_cons (by omega)]
          have : q.length - 2 + 1 = q.length - 1 := by omega
          rw [this, hl]
        have hq' : q = q.take (q.length - 2) ++ q[q.length - 2] :: [none] := by
          rw [← h2, List.take_append_drop]
        generalize ha : q.take (q.length - 2) = a at hq'
        generalize hc : q[q.length - 2] = c at hq'
        have halen : a.length = q.length - 2 := by rw [← ha, List.length_take]; omega
        have hrc : r (c :: [none]) = c := by cases c <;> simp [r]
        have hm := hM a c [none] (by simp) (by
          intro n hn1 hn2 _ y' hh
          have : n = a.length + 1 := by simp at hn2; omega
          subst this
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega)] at hh
          simp [holder] at hh) k (by omega) y
        rw [← hq'] at hm
        rw [hm, ih (a ++ [c]) (by simp; omega) k (by simp; omega) y, hq',
          List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
          r_append [none] c hrc]
    | some x =>
      have hx : holder (q.drop (q.length - 1)) = some x := by rw [hl, hg]; rfl
      let A := fun j => ¬ lets x (q.drop j) (q.length - 1 - j)
      have up : ∀ j, j + 1 < q.length → A j → A (j + 1) := by
        intro j hj aj l
        apply aj
        rw [List.drop_eq_getElem_cons (by omega)]
        have : q.length - 1 - j = (q.length - 1 - (j + 1)) + 1 := by omega
        rw [this]
        simp only [lets]
        exact Or.inr l
      have tk : ∀ j, j < q.length → A j → ∀ y, (coversAt q (sel q) j y ↔ r (q.drop j) = some y) := by
        intro j hj aj y
        rw [hT q x hx j hj aj y, r_first q x hx j hj aj]
        constructor
        · intro e; rw [e]
        · intro e; exact (Option.some.inj e).symm
      by_cases hA : A k
      · exact tk k hk hA y
      -- the first holder let the good go: find the round it did
      have ivt : ∀ d j0, j0 + d = q.length - 1 → ¬ A j0 →
          ∃ j, j0 ≤ j ∧ j + 1 < q.length ∧ ¬ A j ∧ A (j + 1) := by
        intro d
        induction d with
        | zero =>
          intro j0 hj0 nA
          apply absurd _ nA
          show ¬ lets x _ _
          have : q.length - 1 - j0 = 0 := by omega
          rw [this]; simp [lets]
        | succ d ihd =>
          intro j0 hj0 nA
          by_cases a1 : A (j0 + 1)
          · exact ⟨j0, Nat.le_refl _, by omega, nA, a1⟩
          · obtain ⟨j, h1, h2, h3, h4⟩ := ihd (j0 + 1) (by omega) a1
            exact ⟨j, by omega, h2, h3, h4⟩
      obtain ⟨j, hkj, hj, nAj, Aj1⟩ := ivt (q.length - 1 - k) k (by omega) hA
      have hdj : q.drop j = q[j] :: q.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
      have rel : holder (q.drop (j + 1)) = some x ∧ q[j] = none := by
        have l : lets x (q.drop j) (q.length - 1 - j) := Classical.byContradiction nAj
        rw [hdj] at l
        have : q.length - 1 - j = (q.length - 1 - (j + 1)) + 1 := by omega
        rw [this] at l
        simp only [lets] at l
        rcases l with l | l
        · exact l
        · exact absurd l Aj1
      have upAll : ∀ d n, n = j + 1 + d → n < q.length → A n := by
        intro d
        induction d with
        | zero => intro n hn _; subst hn; exact Aj1
        | succ d ihd =>
          intro n hn hn'
          subst hn
          show A (j + 1 + d + 1)
          exact up (j + 1 + d) (by omega) (ihd (j + 1 + d) rfl (by omega))
      have hre : r (q.drop (j + 1)) = some x := r_first q x hx (j + 1) hj Aj1
      have hc : r (none :: q.drop (j + 1)) = none := by simp [r, hre, rel.1]
      have hq' : q = q.take j ++ none :: q.drop (j + 1) := by
        rw [← rel.2, ← hdj, List.take_append_drop]
      have hne : q.drop (j + 1) ≠ [] := by
        intro e; have := congrArg List.length e; simp at this; omega
      generalize ha : q.take j = a at hq'
      generalize he : q.drop (j + 1) = e at hq' hc hne rel
      have halen : a.length = j := by rw [← ha]; simp; omega
      have hm := hM a none e hne (by
        rw [← hq']
        intro n hn1 hn2 hs y' hh k' hk'
        have an := upAll (n - (j + 1)) n (by omega) hn2
        have cv : coversAt q (sel q) n y' := ⟨n, hs, Nat.le_refl _, hn2, hh, by simp [lets]⟩
        have yx := (hT q x hx n hn2 an y').1 cv
        subst yx
        apply lets_release y' e rel.1 (j - k') (q.drop k') (n - k') (by omega)
        rw [List.drop_drop]
        have : k' + (j - k') = j := by omega
        rw [this, hdj, rel.2, ← he]) k (by omega) y
      rw [← hq'] at hm
      rw [hm, ih (a ++ [none]) (by simp; omega) k (by simp; omega) y, hq',
        List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
        r_append e none hc]

/-- Answerability as a standard: the dialogues that `counts` counts. -/
def selA (q : Hist R) (n : Nat) : Prop := ∃ y, counts y (q.drop n)

theorem covers_iff (y : R) (h : Hist R) : covers y h ↔ r h = some y := by
  constructor
  · intro ⟨n, _, c, nl⟩
    exact persist y n h ((counts_iff _ _ (Nat.le_refl _) y (counts_stands c)).1 c) nl
  · intro hr
    obtain ⟨n, hn, hst, hrn, hl⟩ := origin y h hr
    exact ⟨n, hn, (counts_iff _ _ (Nat.le_refl _) y hst).2 hrn, hl⟩

theorem coversAt_selA (q : Hist R) (k : Nat) (hk : k < q.length) (y : R) :
    coversAt q (selA q) k y ↔ r (q.drop k) = some y := by
  rw [← covers_iff]
  constructor
  · rintro ⟨n, ⟨y', c⟩, hkn, hn, hh, nl⟩
    have s := counts_stands c
    unfold stands at s
    rw [hh] at s
    cases s
    refine ⟨n - k, by simp; omega, ?_, nl⟩
    rw [List.drop_drop]
    have : k + (n - k) = n := by omega
    rwa [this]
  · rintro ⟨n, hn, c, nl⟩
    simp at hn
    rw [List.drop_drop] at c
    refine ⟨k + n, ⟨y, c⟩, by omega, by omega, counts_stands c, ?_⟩
    simpa using nl

/-- **Answerability satisfies both axioms**, so they characterise it. -/
theorem answerability_axioms : SelfApplication (R := R) selA ∧ FreshStart (R := R) selA := by
  constructor
  · intro q x hx k hk nl y
    rw [coversAt_selA q k hk y, r_first q x hx k hk nl]
    constructor
    · intro e; exact (Option.some.inj e).symm
    · intro e; rw [e]
  · intro a c e hne lapsed k hk y
    have hrc : r (c :: e) = c := by
      cases hre : r e with
      | none => cases c <;> simp [r, hre]
      | some z =>
        obtain ⟨n', hn', hst, hrn, nl⟩ := origin z e hre
        have hd : (a ++ c :: e).drop (a.length + 1 + n') = e.drop n' := by
          rw [show a.length + 1 + n' = a.length + (n' + 1) by omega, List.drop_append]
          simp
        have l := lapsed (a.length + 1 + n') (by omega) (by simp; omega)
          ⟨z, by rw [hd]; exact (counts_iff _ _ (Nat.le_refl _) z hst).2 hrn⟩ z
          (by rw [hd]; exact hst) a.length (Nat.le_refl _)
        rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length,
          show a.length + 1 + n' - a.length = n' + 1 by omega] at l
        simp only [List.nil_append, lets] at l
        rcases l with ⟨h1, h2⟩ | l
        · subst h2; simp [r, hre, h1]
        · exact absurd l nl
    rw [coversAt_selA _ k (by simp; omega) y, coversAt_selA _ k (by simp; omega) y,
      List.drop_append_of_le_length hk, List.drop_append_of_le_length hk, r_append e c hrc]

/-- **Uniqueness**: every standard that passes the self-application test and starts afresh covers each point
of each history with the robots answerability does. -/
theorem answerability_unique (sel : Hist R → Nat → Prop) (hT : SelfApplication sel) (hM : FreshStart sel)
    (q : Hist R) (k : Nat) (hk : k < q.length) (y : R) :
    coversAt q (sel q) k y ↔ coversAt q (selA q) k y := by
  rw [characterise sel hT hM q.length q (Nat.le_refl _) k hk y, coversAt_selA q k hk y]

/-! ### Neither condition can be dropped

Each condition has a standard that meets the other one and gives a different verdict. *Only the first
dialogue counts* passes the self-application test, but after its robot drops the good and another takes it
up, nobody is covered where `r` names the new holder (`fresh_start_needed`). *No dialogue counts* starts
afresh trivially and covers nobody anywhere (`test_needed`). -/

/-- Only the dialogue begun in the first round counts. -/
def selFirst (q : Hist R) (n : Nat) : Prop := n = q.length - 1

/-- No dialogue counts. -/
def selNone (_ : Hist R) (_ : Nat) : Prop := False

theorem selFirst_test : SelfApplication (R := R) selFirst := by
  intro q x hx k hk nl y
  constructor
  · rintro ⟨n, hn, -, -, hh, -⟩
    simp only [selFirst] at hn
    subst hn
    rw [hx] at hh
    exact (Option.some.inj hh).symm
  · rintro rfl
    exact ⟨q.length - 1, rfl, by omega, by omega, hx, nl⟩

/-- Without fresh start, the self-application test leaves other verdicts. -/
theorem fresh_start_needed : SelfApplication (R := Bool) selFirst ∧
    ¬ coversAt [some true, none, some false] (selFirst [some true, none, some false]) 0 true ∧
    r [some true, none, some false] = some true := by
  refine ⟨selFirst_test, ?_, by decide⟩
  rintro ⟨n, hn, -, -, hh, -⟩
  simp only [selFirst] at hn
  subst hn
  simp [holder] at hh

/-! ### Fresh start can't be read off holdings alone

Could fresh start be replaced by the test applied to every holder whose good was free when it took it up,
"free" meaning that every earlier holder had let it go? No: a robot that seized the good and lost it to the
owner never let go, yet once the owner drops the good a later taker is entitled. In the history below (oldest
first: `true` takes up, `false` seizes, `true` takes back, drops, takes up again) `r` names `true`, but no
point is one where `true` holds a good every earlier holder let go of. Which earlier dialogues are lapsed
depends on which were counted, the recursion fresh start states, so the scope of the test can't be fixed by
holdings alone. -/

/-- Every earlier holder had let the good go by round `m` (`m` rounds back). -/
def freeAt (h : Hist R) (m : Nat) : Prop :=
  ∀ j, j < h.length → m < j → ∀ z, holder (h.drop j) = some z → lets z (h.drop m) (j - m)

theorem lets_take_back : ¬ lets false [some true, none, some true, some false, some true] 3 := by
  simp [lets, holder]

theorem free_scope_too_weak :
    r [some true, none, some true, some false, some true] = some true ∧
      ∀ m, m < 5 → holder ([some true, none, some true, some false, some true].drop m) = some true →
        ¬ lets true [some true, none, some true, some false, some true] m →
        ¬ freeAt [some true, none, some true, some false, some true] m := by
  refine ⟨by decide, ?_⟩
  intro m hm hh nl free
  have hf : holder ([some true, none, some true, some false, some true].drop 3) = some false := rfl
  match m, hm with
  | 0, _ => exact lets_take_back (by simpa using free 3 (by decide) (by decide) false hf)
  | 1, _ => simp [holder] at hh
  | 2, _ => exact nl (by simp [lets, holder])
  | 3, _ => simp [holder] at hh
  | 4, _ => exact nl (by simp [lets, holder])

/-- Without the self-application test, fresh start leaves other verdicts. -/
theorem test_needed : FreshStart (R := Bool) selNone ∧
    ¬ coversAt [some true] (selNone [some true]) 0 true ∧ r [some true] = some true := by
  refine ⟨?_, ?_, by decide⟩
  · intro a c e _ _ k _ y
    simp [coversAt, selNone]
  · rintro ⟨n, hn, -⟩
    exact hn

/-! ### "Alone" can't be dropped (review 2026-12-16 §2)

`SelfApplication` asks that the proposer be covered and that no other robot be. Weakened to the first part,
the proposer covered, the test is met by the standard under which every dialogue counts, and that standard
starts afresh too. Its verdict isn't `r`: after a robot takes the good from its holder, both are covered
(`covered_admits_every`). So exclusive cover is part of the hypothesis, not a consequence of one robot
holding the good at a time. -/

/-- The test weakened to its first half: the first holder's dialogue covers each point it hasn't let go. -/
def SelfApplicationCovered (sel : Hist R → Nat → Prop) : Prop :=
  ∀ (q : Hist R) (x : R), holder (q.drop (q.length - 1)) = some x → ∀ k, k < q.length →
    ¬ lets x (q.drop k) (q.length - 1 - k) → coversAt q (sel q) k x

/-- Every dialogue counts. -/
def selEvery (_ : Hist R) (_ : Nat) : Prop := True

theorem every_fresh : FreshStart (R := R) selEvery := by
  intro a c e _ lapsed k hk y
  have hdk : ∀ (l : Hist R), (a ++ l).drop k = a.drop k ++ l := fun l => List.drop_append_of_le_length hk
  have agree : ∀ n, k ≤ n → n ≤ a.length →
      (holder ((a ++ c :: e).drop n) = some y ∧ ¬ lets y ((a ++ c :: e).drop k) (n - k) ↔
       holder ((a ++ [c]).drop n) = some y ∧ ¬ lets y ((a ++ [c]).drop k) (n - k)) := by
    intro n hkn hna
    have hd : holder ((a ++ c :: e).drop n) = holder ((a ++ [c]).drop n) := by
      rw [List.drop_append_of_le_length hna, List.drop_append_of_le_length hna, holder_append_cons]
    have hl : lets y (a.drop k ++ c :: e) (n - k) ↔ lets y (a.drop k ++ [c]) (n - k) :=
      lets_app y (by simp [holder]) (a.drop k) (n - k) (by simp; omega)
    rw [hd, hdk, hdk, hl]
  constructor
  · rintro ⟨n, -, hkn, hnl, hh, nl⟩
    by_cases hna : n ≤ a.length
    · obtain ⟨hh', nl'⟩ := (agree n hkn hna).1 ⟨hh, nl⟩
      exact ⟨n, trivial, hkn, by simp; omega, hh', nl'⟩
    · exact absurd (lapsed n (by omega) hnl trivial y hh k hk) nl
  · rintro ⟨n, -, hkn, hnl, hh, nl⟩
    have hna : n ≤ a.length := by simp at hnl; omega
    obtain ⟨hh', nl'⟩ := (agree n hkn hna).2 ⟨hh, nl⟩
    exact ⟨n, trivial, hkn, by simp; omega, hh', nl'⟩

/-- With "alone" dropped, every dialogue counting passes and starts afresh, yet after `true` takes the good
from `false` both are covered where `r` names `false`. -/
theorem covered_admits_every : SelfApplicationCovered (R := Bool) selEvery ∧ FreshStart (R := Bool) selEvery ∧
    coversAt [some true, some false] (selEvery [some true, some false]) 0 true ∧
    coversAt [some true, some false] (selEvery [some true, some false]) 0 false ∧
    r [some true, some false] = some false := by
  refine ⟨?_, every_fresh, ⟨0, trivial, Nat.le_refl _, by decide, rfl, by simp [lets]⟩,
    ⟨1, trivial, by decide, by decide, rfl, by simp [lets, holder]⟩, by decide⟩
  intro q x hx k hk nl
  exact ⟨q.length - 1, trivial, by omega, by omega, hx, nl⟩

/-! ### "Alone" from rivalry

Not from F4, but from the test's demand that some verdict survive: if a dialogue presupposes exclusive use of
what it argues from (R2), a verdict meeting every counted dialogue's presupposition exists exactly where at
most one robot is covered (take `V := coversAt` for the other direction). So `covered_survives_alone`
restates "alone" as that demand, a condition on the standard; it derives it from nothing weaker. Without
exclusive presuppositions (a copyable good) the demand is met with two covered (`rivalry_vs_copies`). -/

/-- If each covering dialogue presupposes that its robot may use the good and no other may, and the
verdict `perm` meets them all, then the covered robot is covered alone. -/
theorem alone_of_rivalry {S : Type} (covers perm : S → Prop)
    (hV : ∀ z, covers z → perm z ∧ ∀ w, w ≠ z → ¬ perm w) (x : S) (hx : covers x) :
    ∀ y, covers y ↔ y = x := by
  intro y
  constructor
  · intro hy
    exact Classical.byContradiction fun hne => (hV y hy).2 x (Ne.symm hne) (hV x hx).1
  · rintro rfl; exact hx

/-- The weakened test plus a verdict that refutes no counted dialogue, under exclusive presuppositions,
gives the full test. -/
theorem covered_survives_alone (sel : Hist R → Nat → Prop) (hC : SelfApplicationCovered sel)
    (V : Hist R → Nat → R → Prop)
    (hV : ∀ q k z, coversAt q (sel q) k z → V q k z ∧ ∀ w, w ≠ z → ¬ V q k w) : SelfApplication sel := by
  intro q x hx k hk nl
  exact alone_of_rivalry _ _ (hV q k) x (hC q x hx k hk nl)

/-- Every dialogue counting has no such verdict: after a taking, holder and taker both cover a point. -/
theorem every_no_verdict : ¬ ∃ V : Hist Bool → Nat → Bool → Prop, ∀ q k z,
    coversAt q (selEvery q) k z → V q k z ∧ ∀ w, w ≠ z → ¬ V q k w := by
  rintro ⟨V, hV⟩
  obtain ⟨-, -, ht, hf, -⟩ := covered_admits_every
  exact (hV _ _ _ ht).2 false (by decide) (hV _ _ _ hf).1

/-- Where rivalry fails, so does "alone": two robots covering one point have no verdict when each
dialogue presupposes the good is its alone, and one ("anyone") when each stands on its own copy
(`copies_force_anyone`). So the exclusive right lapses with the exclusive presupposition. -/
theorem rivalry_vs_copies (x y : R) (hxy : x ≠ y) :
    ¬ (∃ v : Verdict R, v = .to x ∧ v = .to y) ∧ (∃ v : Verdict R, usesCopy x v ∧ usesCopy y v) := by
  refine ⟨?_, ⟨.anyone, Or.inr rfl, Or.inr rfl⟩⟩
  rintro ⟨v, rfl, e⟩
  exact hxy (Verdict.to.inj e)

end Characterise

/-! ## R4 from openness (`ae justify openness`)

`characterise` takes R4 from `coversAt`: a dialogue is in force until its robot lets go. Here the lapse rule
is *any* predicate `inF q n k`: the dialogue begun `n` rounds before the end of `q` is in force at the point
`k` rounds before the end. A round is any type `ρ` that records who holds the good (`hold`), so a lapse rule
may also depend on pauses or anything else a round records. Two conditions on the rule:
* `Begins`: a dialogue is in force where it begins;
* `EndsByR5`: a dialogue is no longer in force once its robot has let the good go (R5).

The test is openness: proposed by the robot that holds the good in the first round, the standard leaves it
the good, alone, at every point until it lets go: a claim stays open to criticism until withdrawn, and
letting go is the withdrawal. `openness`: under it and fresh start, every lapse rule that meets both
conditions covers each point with `r`'s robot, which is what answerability with R4 does
(`r4_unique`). Lapsing earlier than letting go fails openness, and later fails R5. -/

section Openness

variable {ρ : Type} (hold : ρ → Holder R)

/-- A counted dialogue of `y` is in force at the point `k` rounds before the end of `q`, under the lapse
rule `inF`. -/
def coversL (inF : List ρ → Nat → Nat → Prop) (q : List ρ) (C : Nat → Prop) (k : Nat) (y : R) : Prop :=
  ∃ n, C n ∧ k ≤ n ∧ n < q.length ∧ holder ((q.map hold).drop n) = some y ∧ inF q n k

def Begins (inF : List ρ → Nat → Nat → Prop) : Prop :=
  ∀ (q : List ρ) n (y : R), n < q.length → holder ((q.map hold).drop n) = some y → inF q n n

def EndsByR5 (inF : List ρ → Nat → Nat → Prop) : Prop :=
  ∀ (q : List ρ) n k (y : R), k ≤ n → n < q.length → holder ((q.map hold).drop n) = some y →
    inF q n k → ¬ lets y ((q.map hold).drop k) (n - k)

/-- Openness: the first holder keeps the good, alone, at every point until it lets go. -/
def Openness (inF : List ρ → Nat → Nat → Prop) (sel : List ρ → Nat → Prop) : Prop :=
  ∀ (q : List ρ) (x : R), holder ((q.map hold).drop (q.length - 1)) = some x → ∀ k, k < q.length →
    ¬ lets x ((q.map hold).drop k) (q.length - 1 - k) → ∀ y, (coversL hold inF q (sel q) k y ↔ y = x)

/-- Fresh start, for any lapse rule: if no dialogue counted before `c` is in force from `c` on, the points
from `c` on are covered as on the history from `c` on. -/
def FreshStartL (inF : List ρ → Nat → Nat → Prop) (sel : List ρ → Nat → Prop) : Prop :=
  ∀ (a : List ρ) (c : ρ) (e : List ρ), e ≠ [] →
    (∀ n, a.length < n → n < (a ++ c :: e).length → sel (a ++ c :: e) n → ∀ (y : R),
      holder (((a ++ c :: e).map hold).drop n) = some y → ∀ k, k ≤ a.length → ¬ inF (a ++ c :: e) n k) →
    ∀ k, k ≤ a.length → ∀ y,
      (coversL hold inF (a ++ c :: e) (sel (a ++ c :: e)) k y ↔ coversL hold inF (a ++ [c]) (sel (a ++ [c])) k y)

/-- **R4 from openness.** Whatever the lapse rule, if dialogues are in force where they begin and lapse by
the time their robot lets go (R5), openness and fresh start leave at every point exactly `r`'s robot: the
verdict of answerability with R4. -/
theorem openness (inF : List ρ → Nat → Nat → Prop) (sel : List ρ → Nat → Prop)
    (hB : Begins hold inF) (h5 : EndsByR5 hold inF) (hT : Openness hold inF sel) (hM : FreshStartL hold inF sel) :
    ∀ (N : Nat) (q : List ρ), q.length ≤ N → ∀ k, k < q.length → ∀ y,
      (coversL hold inF q (sel q) k y ↔ r ((q.map hold).drop k) = some y) := by
  intro N
  induction N with
  | zero => intro q hq k hk; omega
  | succ N ih =>
    intro q hq k hk y
    have hlen : (q.map hold).length = q.length := List.length_map ..
    have hl : (q.map hold).drop (q.length - 1) = [(q.map hold)[q.length - 1]'(by omega)] := by
      rw [List.drop_eq_getElem_cons (by omega)]
      have : q.length - 1 + 1 = (q.map hold).length := by omega
      rw [this, List.drop_length]
    cases hg : (q.map hold)[q.length - 1]'(by omega) with
    | none =>
      rw [hg] at hl
      by_cases hk1 : k = q.length - 1
      · subst hk1
        rw [hl, r_single]
        constructor
        · rintro ⟨n, _, hkn, hn, hh, _⟩
          have : n = q.length - 1 := by omega
          subst this
          rw [hl] at hh
          simp [holder] at hh
        · intro h; simp at h
      · have hq' : q = q.take (q.length - 2) ++ q[q.length - 2]'(by omega) :: [q[q.length - 1]'(by omega)] := by
          have h2 : q.drop (q.length - 2) = q[q.length - 2]'(by omega) :: [q[q.length - 1]'(by omega)] := by
            rw [List.drop_eq_getElem_cons (by omega)]
            have : q.length - 2 + 1 = q.length - 1 := by omega
            rw [this, List.drop_eq_getElem_cons (by omega)]
            have : q.length - 1 + 1 = q.length := by omega
            rw [this, List.drop_length]
          rw [← h2, List.take_append_drop]
        have hlast : hold (q[q.length - 1]'(by omega)) = none := by
          rw [← hg]; simp
        generalize ha : q.take (q.length - 2) = a at hq'
        generalize hc : q[q.length - 2]'(by omega) = c at hq'
        generalize hd : q[q.length - 1]'(by omega) = d at hq' hlast
        have halen : a.length = q.length - 2 := by rw [← ha, List.length_take]; omega
        have hrc : r (hold c :: [hold d]) = hold c := by rw [hlast]; cases hold c <;> simp [r]
        have hm := hM a c [d] (by simp) (by
          intro n hn1 hn2 _ y' hh
          have : n = a.length + 1 := by simp at hn2; omega
          subst this
          simp only [List.map_append, List.map_cons, List.map_nil] at hh
          rw [List.drop_append, List.drop_eq_nil_of_le (by simp)] at hh
          simp [holder, hlast] at hh) k (by omega) y
        rw [← hq'] at hm
        rw [hm, ih (a ++ [c]) (by simp; omega) k (by simp; omega) y, hq']
        simp only [List.map_append, List.map_cons, List.map_nil]
        rw [List.drop_append_of_le_length (by simp; omega), List.drop_append_of_le_length (by simp; omega),
          r_append [hold d] (hold c) hrc]
    | some x =>
      have hx : holder ((q.map hold).drop (q.length - 1)) = some x := by rw [hl, hg]; rfl
      let A := fun j => ¬ lets x ((q.map hold).drop j) (q.length - 1 - j)
      have up : ∀ j, j + 1 < q.length → A j → A (j + 1) := by
        intro j hj aj l
        apply aj
        rw [List.drop_eq_getElem_cons (by omega)]
        have : q.length - 1 - j = (q.length - 1 - (j + 1)) + 1 := by omega
        rw [this]
        simp only [lets]
        exact Or.inr l
      have rf : ∀ j, j < q.length → A j → r ((q.map hold).drop j) = some x := by
        intro j hj aj
        have := r_first (q.map hold) x (by rw [hlen]; exact hx) j (by omega) (by rw [hlen]; exact aj)
        exact this
      have tk : ∀ j, j < q.length → A j → ∀ y, (coversL hold inF q (sel q) j y ↔ r ((q.map hold).drop j) = some y) := by
        intro j hj aj y
        rw [hT q x hx j hj aj y, rf j hj aj]
        constructor
        · intro e; rw [e]
        · intro e; exact (Option.some.inj e).symm
      by_cases hA : A k
      · exact tk k hk hA y
      have ivt : ∀ d j0, j0 + d = q.length - 1 → ¬ A j0 →
          ∃ j, j0 ≤ j ∧ j + 1 < q.length ∧ ¬ A j ∧ A (j + 1) := by
        intro d
        induction d with
        | zero =>
          intro j0 hj0 nA
          apply absurd _ nA
          show ¬ lets x _ _
          have : q.length - 1 - j0 = 0 := by omega
          rw [this]; simp [lets]
        | succ d ihd =>
          intro j0 hj0 nA
          by_cases a1 : A (j0 + 1)
          · exact ⟨j0, Nat.le_refl _, by omega, nA, a1⟩
          · obtain ⟨j, h1, h2, h3, h4⟩ := ihd (j0 + 1) (by omega) a1
            exact ⟨j, by omega, h2, h3, h4⟩
      obtain ⟨j, hkj, hj, nAj, Aj1⟩ := ivt (q.length - 1 - k) k (by omega) hA
      have hdj : (q.map hold).drop j = (q.map hold)[j]'(by omega) :: (q.map hold).drop (j + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have rel : holder ((q.map hold).drop (j + 1)) = some x ∧ (q.map hold)[j]'(by omega) = none := by
        have l : lets x ((q.map hold).drop j) (q.length - 1 - j) := Classical.byContradiction nAj
        rw [hdj] at l
        have : q.length - 1 - j = (q.length - 1 - (j + 1)) + 1 := by omega
        rw [this] at l
        simp only [lets] at l
        rcases l with l | l
        · exact l
        · exact absurd l Aj1
      have upAll : ∀ d n, n = j + 1 + d → n < q.length → A n := by
        intro d
        induction d with
        | zero => intro n hn _; subst hn; exact Aj1
        | succ d ihd =>
          intro n hn hn'
          subst hn
          show A (j + 1 + d + 1)
          exact up (j + 1 + d) (by omega) (ihd (j + 1 + d) rfl (by omega))
      have hre : r ((q.map hold).drop (j + 1)) = some x := rf (j + 1) hj Aj1
      have hc : r (none :: (q.map hold).drop (j + 1)) = none := by simp [r, hre, rel.1]
      have hq' : q = q.take j ++ q[j]'(by omega) :: q.drop (j + 1) := by
        rw [← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
      have hcj : hold (q[j]'(by omega)) = none := by rw [← rel.2]; simp
      have hne : q.drop (j + 1) ≠ [] := by
        intro e; have := congrArg List.length e; simp at this; omega
      have hme : (q.drop (j + 1)).map hold = (q.map hold).drop (j + 1) := by simp [List.map_drop]
      generalize ha : q.take j = a at hq'
      generalize hcc : q[j]'(by omega) = c at hq' hcj
      generalize he : q.drop (j + 1) = e at hq' hne hme
      rw [← hme] at hc rel
      have halen : a.length = j := by rw [← ha, List.length_take]; omega
      have hm := hM a c e hne (by
        rw [← hq']
        intro n hn1 hn2 hs y' hh k' hk' inf
        have an := upAll (n - (j + 1)) n (by omega) hn2
        have cv : coversL hold inF q (sel q) n y' := ⟨n, hs, Nat.le_refl _, hn2, hh, hB q n y' hn2 hh⟩
        have yx := (hT q x hx n hn2 an y').1 cv
        subst yx
        apply h5 q n k' y' (by omega) hn2 hh inf
        apply lets_release y' (e.map hold) rel.1 (j - k') ((q.map hold).drop k') (n - k') (by omega)
        rw [List.drop_drop]
        have : k' + (j - k') = j := by omega
        rw [this, hq']
        simp only [List.map_append, List.map_cons]
        rw [List.drop_append_of_le_length (by simp; omega)]
        simp [halen, hcj]) k (by omega) y
      rw [← hq'] at hm
      rw [hm, ih (a ++ [c]) (by simp; omega) k (by simp; omega) y, hq']
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.drop_append_of_le_length (by simp; omega), List.drop_append_of_le_length (by simp; omega),
        hcj, r_append (e.map hold) none hc]

/-- R4 as a lapse rule: in force until its robot lets go. -/
def inR4 (q : Hist R) (n k : Nat) : Prop := ∀ y, holder (q.drop n) = some y → ¬ lets y (q.drop k) (n - k)

theorem coversL_r4 (q : Hist R) (C : Nat → Prop) (k : Nat) (y : R) :
    coversL id inR4 q C k y ↔ coversAt q C k y := by
  simp only [coversL, coversAt, inR4, List.map_id]
  constructor
  · rintro ⟨n, c, hkn, hn, hh, inf⟩; exact ⟨n, c, hkn, hn, hh, inf y hh⟩
  · rintro ⟨n, c, hkn, hn, hh, nl⟩
    refine ⟨n, c, hkn, hn, hh, ?_⟩
    intro y' hh'
    rw [hh] at hh'
    cases hh'
    exact nl

/-- **Answerability with R4 meets every condition**, so `openness` determines its verdict, and any lapse
rule that meets them agrees with it at every point of every history. -/
theorem r4_unique (inF : List ρ → Nat → Nat → Prop) (sel : List ρ → Nat → Prop)
    (hB : Begins hold inF) (h5 : EndsByR5 hold inF) (hT : Openness hold inF sel) (hM : FreshStartL hold inF sel)
    (q : List ρ) (k : Nat) (hk : k < q.length) (y : R) :
    coversL hold inF q (sel q) k y ↔ coversL id inR4 (q.map hold) (selA (q.map hold)) k y := by
  rw [openness hold inF sel hB h5 hT hM q.length q (Nat.le_refl _) k hk y, coversL_r4,
    coversAt_selA _ k (by simp; omega) y]

theorem r4_conditions : Begins (R := R) id inR4 ∧ EndsByR5 (R := R) id inR4 ∧
    Openness (R := R) id inR4 selA ∧ FreshStartL (R := R) id inR4 selA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q n y _ _ y' _; simp [lets]
  · intro q n k y _ _ hh inf
    simp only [List.map_id] at hh inf ⊢
    exact inf y hh
  · intro q x hx k hk nl y
    simp only [List.map_id] at hx nl
    rw [coversL_r4]
    exact answerability_axioms.1 q x hx k hk nl y
  · intro a c e hne lapsed k hk y
    rw [coversL_r4, coversL_r4]
    apply answerability_axioms.2 a c e hne _ k hk y
    intro n hn1 hn2 hs y' hh k' hk'
    have := lapsed n hn1 hn2 hs y' (by simpa using hh) k' hk'
    simp only [inR4] at this
    exact Classical.byContradiction fun nl => this (fun y'' hh'' => by
      rw [hh] at hh''
      cases hh''
      exact nl)

/-! ### Openness can't be dropped

A lapse rule under which a dialogue is in force only where it begins ("only while arguing", at its
narrowest) meets `Begins` and `EndsByR5`, and with every dialogue counted it starts afresh. Its verdict is
whoever holds the good: possession as title. After a robot takes the good from its holder, it is covered
where `r` names the holder (`openness_needed`). Openness is the condition it fails. -/

/-- In force only in the round it begins. -/
def inNow (_ : Hist R) (n k : Nat) : Prop := k = n

/-- Every dialogue counts. -/
def selAll (_ : Hist R) (_ : Nat) : Prop := True

theorem openness_needed : Begins (R := Bool) id inNow ∧ EndsByR5 (R := Bool) id inNow ∧
    FreshStartL (R := Bool) id inNow selAll ∧
    coversL id inNow [some true, some false] (selAll [some true, some false]) 0 true ∧
    r [some true, some false] = some false := by
  refine ⟨?_, ?_, ?_, ⟨0, trivial, Nat.le_refl _, by decide, rfl, rfl⟩, by decide⟩
  · intro q n y _ _; rfl
  · intro q n k y _ _ _ inf
    simp only [inNow] at inf
    subst inf
    simp [lets]
  · intro a c e _ _ k hk y
    simp only [coversL, selAll, inNow, List.map_id, true_and]
    have hd : holder ((a ++ c :: e).drop k) = holder ((a ++ [c]).drop k) := by
      rw [List.drop_append_of_le_length hk, List.drop_append_of_le_length hk, holder_append_cons]
    constructor
    · rintro ⟨n, hkn, -, hh, rfl⟩
      exact ⟨k, Nat.le_refl _, by simp; omega, by rw [← hd]; exact hh, rfl⟩
    · rintro ⟨n, hkn, -, hh, rfl⟩
      exact ⟨k, Nat.le_refl _, by simp; omega, by rw [hd]; exact hh, rfl⟩

/-! ### R5 can't be dropped

Openness ties the proposer to the good until it lets go, and R5 says what letting go is: a release (the
holder held it, then nobody did). Read instead as *losing hold*, any change from the holder to someone
else, openness no longer protects against a taking: possession as title ("in force only where it begins",
every dialogue counted) meets openness so read, and differs from `r` (`r5_needed`). -/

/-- Robot `x` lost hold of the good in one of the last `n` rounds of `h`: it held it, then didn't. -/
def lost (x : R) : Hist R → Nat → Prop
  | _, 0 => False
  | [], _ + 1 => False
  | g :: h, n + 1 => (holder h = some x ∧ g ≠ some x) ∨ lost x h n

/-- Openness with letting go read as `rel`. -/
def OpennessBy (rel : R → Hist R → Nat → Prop) (inF : Hist R → Nat → Nat → Prop) (sel : Hist R → Nat → Prop) :
    Prop :=
  ∀ (q : Hist R) (x : R), holder (q.drop (q.length - 1)) = some x → ∀ k, k < q.length →
    ¬ rel x (q.drop k) (q.length - 1 - k) → ∀ y, (coversL id inF q (sel q) k y ↔ y = x)

theorem holds_unless_lost (x : R) : ∀ (n : Nat) (h : Hist R), holder (h.drop n) = some x → ¬ lost x h n →
    holder h = some x := by
  intro n
  induction n with
  | zero => intro h hd _; simpa using hd
  | succ n ih =>
    intro h hd nl
    cases h with
    | nil => simp [holder] at hd
    | cons g h =>
      simp only [lost, not_or] at nl
      simp only [List.drop_succ_cons] at hd
      have hh := ih h hd nl.2
      simp only [holder]
      by_cases e : g = some x
      · exact e
      · exact absurd ⟨hh, e⟩ nl.1

theorem r5_needed : OpennessBy (R := Bool) lost inNow selAll ∧
    coversL id inNow [some true, some false] (selAll [some true, some false]) 0 true ∧
    r [some true, some false] = some false := by
  refine ⟨?_, ⟨0, trivial, Nat.le_refl _, by decide, rfl, rfl⟩, by decide⟩
  intro q x hx k hk nl y
  have hq : holder (q.drop k) = some x := by
    apply holds_unless_lost x (q.length - 1 - k) (q.drop k) _ nl
    rw [List.drop_drop, show k + (q.length - 1 - k) = q.length - 1 by omega]
    exact hx
  simp only [coversL, selAll, inNow, List.map_id, true_and]
  constructor
  · rintro ⟨n, -, -, hh, rfl⟩
    rw [hq] at hh
    exact (Option.some.inj hh).symm
  · rintro rfl
    exact ⟨k, Nat.le_refl _, hk, hq, rfl⟩


/-! ### Resets (F6; `ae justify --resets`, result 10)

A round may also record a reset: the robot that lost the memory of its dialogues (`(holder, reset)`).
Given F6, the test's proposer is the robot, which is its body, so it is the same proposer after a reset.
Persistence: every lapse rule that meets the conditions has `r`'s verdict on the holder track alone, so a
reset changes nothing (`resets_change_nothing`). Lapse: a rule under which a reset ends the robot's
dialogues, as if it had let go, fails openness, whatever counts: A holds the good, then is reset as B takes
it, and A, which never let go, is no longer covered (`reset_lapse_fails`). A memory view of identity
escapes only by denying F6: then the reset robot is a new proposer. -/

/-- The verdict ignores resets: two histories with the same holders are covered alike. -/
theorem resets_change_nothing (inF : List (Holder R × Option R) → Nat → Nat → Prop)
    (sel : List (Holder R × Option R) → Nat → Prop)
    (hB : Begins Prod.fst inF) (h5 : EndsByR5 Prod.fst inF) (hT : Openness Prod.fst inF sel)
    (hM : FreshStartL Prod.fst inF sel) (q q' : List (Holder R × Option R)) (e : q.map Prod.fst = q'.map Prod.fst)
    (k : Nat) (hk : k < q.length) (y : R) :
    coversL Prod.fst inF q (sel q) k y ↔ coversL Prod.fst inF q' (sel q') k y := by
  have hl : q.length = q'.length := by simpa using congrArg List.length e
  rw [openness Prod.fst inF sel hB h5 hT hM _ q (Nat.le_refl _) k hk y,
    openness Prod.fst inF sel hB h5 hT hM _ q' (Nat.le_refl _) k (hl ▸ hk) y, e]

/-- R4, and lapse at a reset of the dialogue's robot in a later round. -/
def inLapse (q : List (Holder R × Option R)) (n k : Nat) : Prop :=
  inR4 (q.map Prod.fst) n k ∧ ∀ i, k ≤ i → i < n → ∀ y, holder ((q.map Prod.fst).drop n) = some y →
    (q.getD i (none, none)).2 ≠ some y

theorem reset_lapse_fails (sel : List (Holder Bool × Option Bool) → Nat → Prop) :
    ¬ Openness Prod.fst inLapse sel := by
  intro hT
  have := (hT [(some false, some true), (some true, none)] true rfl 0 (by decide) (by simp [lets, holder]) true).2 rfl
  obtain ⟨n, -, -, hn, hh, -, hr⟩ := this
  have : n = 1 := by
    rcases (show n = 0 ∨ n = 1 by simp at hn; omega) with rfl | rfl
    · simp [holder] at hh
    · rfl
  subst this
  exact hr 0 (Nat.le_refl _) (by decide) true hh rfl

end Openness

/-! ## Several goods, characterised (open question 013)

`characterise` reads one good's history. A standard for several goods may make one good's verdict depend on
the others' histories ("whoever holds more goods"). Here a standard is a family `sel k`, one per good, each
reading the whole joint history `List (K → Holder R)`. The test and fresh start are stated good by good over
joint histories, so a split cuts every good at the same round. Both are instances of `Openness` and
`FreshStartL` with a round that is the joint holding and `hold` reading good `k`, and `openness`, proved for
any round type, gives the characterisation. Answerability, read good by good (`selAS`), meets both
(`answerabilityS_conditions`), so the conditions aren't vacuous and every standard that meets them agrees
with it at every point of every good (`answerabilityS_unique`). -/

section CharacteriseS

/-- R4 on good `k`'s track of a joint history: a dialogue begun `n` rounds back is in force `j` rounds back
until its robot lets the good go. -/
def inS (k : K) (q : List (K → Holder R)) (n j : Nat) : Prop := inR4 (track k q) n j

theorem coversL_track (k : K) (q : List (K → Holder R)) (C : Nat → Prop) (j : Nat) (y : R) :
    coversL (fun f : K → Holder R => f k) (inS k) q C j y ↔ coversL id inR4 (track k q) C j y := by
  simp only [coversL, inS, track, List.map_id, List.length_map]

theorem track_append (k : K) (a e : List (K → Holder R)) (c : K → Holder R) :
    track k (a ++ c :: e) = track k a ++ c k :: track k e := by
  simp [track]

/-- **Several goods, characterised.** If each good's standard, reading every good's history, passes the
self-application test and starts afresh, then the robots it covers at a point are exactly `r`'s for that
good's track: first possession, good by good, whatever the other goods' histories. -/
theorem characteriseS (sel : K → List (K → Holder R) → Nat → Prop)
    (hT : ∀ k, Openness (fun f : K → Holder R => f k) (inS k) (sel k))
    (hM : ∀ k, FreshStartL (fun f : K → Holder R => f k) (inS k) (sel k))
    (k : K) (q : List (K → Holder R)) (j : Nat) (hj : j < q.length) (y : R) :
    coversL (fun f : K → Holder R => f k) (inS k) q (sel k q) j y ↔ r ((track k q).drop j) = some y := by
  have hB : Begins (fun f : K → Holder R => f k) (inS k) := by
    intro q n y _ _ y' _; simp [lets]
  have h5 : EndsByR5 (fun f : K → Holder R => f k) (inS k) := by
    intro q n j y _ _ hh inf
    exact inf y hh
  exact openness _ (inS k) (sel k) hB h5 (hT k) (hM k) q.length q (Nat.le_refl _) j hj y

/-- **From control to the verdict, in one statement.** Any standard that passes the self-application test
and starts afresh covers each point with whoever the ownership rule fixed by the three principles of
control (P0, P1, P2) entitles: the chain control, possession, the only passing standard. -/
theorem characterise_title (sel : Hist R → Nat → Prop) (hT : SelfApplication sel) (hM : FreshStart sel)
    (f : Hist R → Holder R) (t : TitleRule f) (q : Hist R) (k : Nat) (hk : k < q.length) (y : R) :
    coversAt q (sel q) k y ↔ f (q.drop k) = some y := by
  rw [title_unique f t]
  exact characterise sel hT hM q.length q (Nat.le_refl _) k hk y

theorem validE_tail : ∀ (e : Ev R) (es : List (Ev R)), ValidE (e :: es) → ValidE es
  | .keep, _, v => v
  | .takeUp _, _, v => v.1
  | .release, _, v => v.1
  | .deliver _, _, v => v.1
  | .seize _, _, v => v.1

theorem validE_drop : ∀ (m : Nat) (es : List (Ev R)), ValidE es → ValidE (es.drop m)
  | 0, _, v => v
  | _ + 1, [], v => v
  | m + 1, e :: es, v => validE_drop m es (validE_tail e es v)

/-- Each event point of a labelled history is a point of its encoding: the encoding of what happened up to
it is a suffix of the whole encoding. -/
theorem encode_drop : ∀ (es : List (Ev R)) (m : Nat), ∃ k, (encode es).drop k = encode (es.drop m)
  | _, 0 => ⟨0, rfl⟩
  | [], _ + 1 => ⟨0, rfl⟩
  | e :: es, m + 1 => by
    obtain ⟨k, hk⟩ := encode_drop es m
    cases e with
    | keep => exact ⟨k + 1, by simpa [encode] using hk⟩
    | takeUp _ => exact ⟨k + 1, by simpa [encode] using hk⟩
    | release => exact ⟨k + 1, by simpa [encode] using hk⟩
    | deliver _ => exact ⟨k + 2, by simpa [encode] using hk⟩
    | seize _ => exact ⟨k + 1, by simpa [encode] using hk⟩

theorem encode_ne_nil : ∀ (e : Ev R) (es : List (Ev R)), encode (e :: es) ≠ []
  | .keep, _ => by simp [encode]
  | .takeUp _, _ => by simp [encode]
  | .release, _ => by simp [encode]
  | .deliver _, _ => by simp [encode]
  | .seize _, _ => by simp [encode]

/-- **The characterisation over labelled events.** At every event point of a possible labelled history, any
standard that passes the self-application test and starts afresh covers the point with whoever labelled
title entitles there: take-up, release, delivery and seizure, with no encoding left to the reader. -/
theorem characterise_labelled (sel : Hist R → Nat → Prop) (hT : SelfApplication sel) (hM : FreshStart sel)
    (es : List (Ev R)) (v : ValidE es) (m : Nat) (hm : m < es.length) (y : R) :
    ∃ k, k < (encode es).length ∧ (coversAt (encode es) (sel (encode es)) k y ↔ rE (es.drop m) = some y) := by
  obtain ⟨k, hk⟩ := encode_drop es m
  have hne : encode (es.drop m) ≠ [] := by
    cases hd : es.drop m with
    | nil => simp at hd; omega
    | cons e t => exact encode_ne_nil e t
  have hkl : k < (encode es).length := by
    rcases Nat.lt_or_ge k (encode es).length with h | h
    · exact h
    · exact (hne (hk.symm.trans (List.drop_eq_nil_of_le h))).elim
  refine ⟨k, hkl, ?_⟩
  rw [characterise sel hT hM (encode es).length (encode es) (Nat.le_refl _) k hkl y, hk]
  rw [(labelled_agrees (es.drop m) (validE_drop m es v)).1]

/-- The same for any number of goods, with a rule meeting the three principles on each good's track. -/
theorem characteriseS_title (sel : K → List (K → Holder R) → Nat → Prop)
    (hT : ∀ k, Openness (fun f : K → Holder R => f k) (inS k) (sel k))
    (hM : ∀ k, FreshStartL (fun f : K → Holder R => f k) (inS k) (sel k))
    (f : Hist R → Holder R) (t : TitleRule f)
    (k : K) (q : List (K → Holder R)) (j : Nat) (hj : j < q.length) (y : R) :
    coversL (fun f : K → Holder R => f k) (inS k) q (sel k q) j y ↔ f ((track k q).drop j) = some y := by
  rw [title_unique f t]
  exact characteriseS sel hT hM k q j hj y

theorem encode2_drop : ∀ (m : Nat) (es : List (Ev R)), (encode2 es).drop (2 * m) = encode2 (es.drop m)
  | 0, _ => rfl
  | _ + 1, [] => by simp [encode2]
  | m + 1, e :: es => by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
    simp only [encode2, List.drop_succ_cons, List.drop]
    exact encode2_drop m es

theorem encode2_length : ∀ es : List (Ev R), (encode2 es).length = 2 * es.length
  | [] => rfl
  | _ :: es => by simp [encode2, encode2_length es]; omega

/-- The events of one good, round by round. -/
def trackE (k : K) (q : List (K → Ev R)) : List (Ev R) := q.map (fun f => f k)

/-- Several goods' labelled rounds, each as a release phase and a take-up phase for every good at once. -/
def encodeS : List (K → Ev R) → List (K → Holder R)
  | [] => []
  | g :: q => (fun k => sndE (g k) (holdE (trackE k q))) :: (fun k => fstE (g k) (holdE (trackE k q))) :: encodeS q

theorem track_encodeS (k : K) : ∀ q : List (K → Ev R), track k (encodeS q) = encode2 (trackE k q)
  | [] => rfl
  | g :: q => by
    simp only [encodeS, encode2, track, trackE, List.map_cons]
    have := track_encodeS k q
    simp only [track, trackE] at this
    rw [this]

/-- **The characterisation over labelled events, for any number of goods.** At every event point, on each
good whose events are possible, any family of standards that passes the test and starts afresh covers the
point with whoever labelled title entitles there. -/
theorem characteriseS_labelled (sel : K → List (K → Holder R) → Nat → Prop)
    (hT : ∀ k, Openness (fun f : K → Holder R => f k) (inS k) (sel k))
    (hM : ∀ k, FreshStartL (fun f : K → Holder R => f k) (inS k) (sel k))
    (k : K) (q : List (K → Ev R)) (v : ValidE (trackE k q)) (m : Nat) (hm : m < q.length) (y : R) :
    coversL (fun f : K → Holder R => f k) (inS k) (encodeS q) (sel k (encodeS q)) (2 * m) y ↔
      rE ((trackE k q).drop m) = some y := by
  have hl : 2 * m < (encodeS q).length := by
    have := encode2_length (trackE k q)
    rw [← track_encodeS k q] at this
    simp only [track, List.length_map, trackE] at this
    omega
  rw [characteriseS sel hT hM k (encodeS q) (2 * m) hl y, track_encodeS, encode2_drop,
    (labelled_agrees2 _ (validE_drop m _ v)).1]

/-- Deadlock for several goods: on each good's track, title moves only by its holder's release. -/
theorem title_moves_only_by_releaseS (a : R) (k : K) (g : K → Holder R) (q : List (K → Holder R))
    (e : r (track k q) = some a) (moved : r (track k (g :: q)) ≠ some a) :
    holder (track k q) = some a ∧ g k = none :=
  title_moves_only_by_release a (g k) (track k q) e moved

/-- Answerability for several goods: on each good, the dialogues `counts` counts on its track. -/
def selAS (k : K) (q : List (K → Holder R)) (n : Nat) : Prop := selA (track k q) n

/-- **Answerability meets both conditions**, good by good. -/
theorem answerabilityS_conditions (k : K) :
    Openness (fun f : K → Holder R => f k) (inS k) (selAS (R := R) k) ∧
      FreshStartL (fun f : K → Holder R => f k) (inS k) (selAS (R := R) k) := by
  obtain ⟨_, _, hO, hF⟩ := r4_conditions (R := R)
  constructor
  · intro q x hx j hj nl y
    rw [coversL_track]
    exact hO (track k q) x (by simpa [track] using hx) j (by simpa [track_length] using hj)
      (by simpa [track] using nl) y
  · intro a c e hne lapsed j hj y
    rw [coversL_track, coversL_track]
    have := hF (track k a) (c k) (track k e) (by simpa [track] using hne) (by
      intro n hn1 hn2 hs y' hh j' hj'
      have := lapsed n (by simpa [track_length] using hn1) (by simpa [track_length, track_append] using hn2)
        (by simpa [selAS, track_append] using hs) y' (by simpa [track, List.map_append] using hh) j'
        (by simpa [track_length] using hj')
      simpa [inS, track_append] using this) j (by simpa [track_length] using hj) y
    have e1 : selAS k (a ++ c :: e) = selA (track k a ++ c k :: track k e) := by
      funext n; simp only [selAS, track_append]
    have e2 : selAS k (a ++ [c]) = selA (R := R) (track k a ++ [c k]) := by
      funext n; simp [selAS, track]
    rw [e1, e2, track_append, show track k (a ++ [c]) = track k a ++ [c k] by simp [track]]
    exact this

/-- **Uniqueness for several goods**: every family of standards that passes the test and starts afresh,
good by good, covers each point of each good with the robots answerability does. -/
theorem answerabilityS_unique (sel : K → List (K → Holder R) → Nat → Prop)
    (hT : ∀ k, Openness (fun f : K → Holder R => f k) (inS k) (sel k))
    (hM : ∀ k, FreshStartL (fun f : K → Holder R => f k) (inS k) (sel k))
    (k : K) (q : List (K → Holder R)) (j : Nat) (hj : j < q.length) (y : R) :
    coversL (fun f : K → Holder R => f k) (inS k) q (sel k q) j y ↔
      coversL (fun f : K → Holder R => f k) (inS k) q (selAS k q) j y := by
  rw [characteriseS sel hT hM k q j hj y,
    characteriseS selAS (fun k => (answerabilityS_conditions k).1) (fun k => (answerabilityS_conditions k).2) k q j hj y]

end CharacteriseS

/-! ## Forced sale (`ae justify sale`, result 37)

A forced sale takes a good and pays for it with another. Under R5 a holder lets a good go only by
releasing it, so the price never enters the verdict: whatever happens to every other good, an entitled
holder that hasn't released the good keeps it (`forced_sale`). The reading that counts being paid as
letting go says the seller let go where R5 says it didn't (`sale_not_r5`); it is a case of letting go read
as losing hold (`r5_needed`). -/

section Sale
variable {K : Type}

theorem forced_sale (k : K) (x : R) (n : Nat) (h : List (K → Holder R))
    (hx : r (track k (h.drop n)) = some x) (hl : ¬ lets x (track k h) n) : r (track k h) = some x :=
  persist x n (track k h) (by rw [← track_drop]; exact hx) hl

/-- Robot `x` lost hold of good `k` in the last round of `h` and got hold of another good: it was paid. -/
def soldBy (x : R) (k : K) : List (K → Holder R) → Prop
  | f :: f' :: _ => f' k = some x ∧ f k ≠ some x ∧ ∃ m, m ≠ k ∧ f' m ≠ some x ∧ f m = some x
  | _ => False

/-- Goods `true` (taken) and `false` (the price); robots `true` (A, the holder) and `false` (B). A holds
the good, B the price; then B takes the good and A gets the price. -/
theorem sale_not_r5 :
    let h : List (Bool → Holder Bool) := [fun k => some (!k), fun k => some k]
    soldBy true true h ∧ ¬ lets true (track true h) 1 ∧ r (track true h) = some true := by
  refine ⟨⟨rfl, by decide, false, by decide, by decide, rfl⟩, ?_, by decide⟩
  simp [lets, track, holder]

end Sale

end AE

/-!
# The rival standards, executable

The self-application test for every standard of `rust/src/justify.rs`, on single histories of one resource
for up to three robots (`0` is A, `1` is B, `2` is C). A track lists who holds the resource round by round, in time order;
entry 0 is before the first round (nobody holds the good, a robot controls its own body). Dialogues of a
robot stand on its own body, and on the good where it holds it; they count in the order the standard ranks
them, each checked against the dialogues counted before it, and a resource at a point may take the values
every counted dialogue covering it allows.

Each rival fails with a witness checked by `decide` below. `passes` above proves that answerability passes
on every history, and the theorems at the end verify every history of up to 4 rounds (two robots) and 3
(three robots) in the kernel. Rust's reports couple a dialogue's body and good (a dialogue that loses on the good loses its body too); this model keeps them apart,
as Rust's split mode does, which `ae justify exec-table` runs and whose witnesses are these (`ae justify witnesses`).
-/

namespace AE.Exec

inductive Order where
  | earlier | later | all | neither | authority
  deriving DecidableEq

structure Std where
  name : String
  order : Order
  anyTime : Bool
  exclusive : Bool
  /-- dialogues stand on the good their robot holds -/
  reliance : Bool

def answerability : Std := ⟨"answerability", .earlier, true, true, true⟩
def later : Std := ⟨"later", .later, true, true, true⟩
def all : Std := ⟨"all", .all, true, true, true⟩
def neither : Std := ⟨"neither", .neither, true, true, true⟩
def authority : Std := ⟨"authority", .authority, true, true, true⟩
def actual : Std := ⟨"actual", .earlier, false, true, true⟩
def shared : Std := ⟨"shared", .earlier, true, false, true⟩
/-- Answerability without `reliance`: no dialogue stands on the good. -/
def noStanding : Std := ⟨"no reliance", .earlier, true, true, false⟩
def standards : List Std := [answerability, later, all, neither, authority, actual, shared]

/-- The values a resource may take at a point: A, B, anyone, no one. -/
structure Vals where
  a : Bool
  b : Bool
  c : Bool
  free : Bool
  none : Bool
  deriving DecidableEq

abbrev Robot := Fin 3

def Vals.top : Vals := ⟨true, true, true, true, true⟩
def Vals.inter (u v : Vals) : Vals := ⟨u.a && v.a, u.b && v.b, u.c && v.c, u.free && v.free, u.none && v.none⟩
def Vals.empty (v : Vals) : Bool := !(v.a || v.b || v.c || v.free || v.none)
def only (x : Robot) : Vals := ⟨x == 0, x == 1, x == 2, false, false⟩
def mask (st : Std) (x : Robot) : Vals := if st.exclusive then only x else { only x with free := true }

abbrev Track := List (Option Robot)

def get (H : Track) (i : Nat) : Option Robot := H.getD i none
def last (H : Track) : Nat := H.length - 1
/-- The points: every round, entries `1..last`. -/
def points (H : Track) : List Nat := (List.range (last H)).map (· + 1)

inductive Kind where
  | good
  | body (o : Robot)

def released (H : Track) (x : Robot) (i : Nat) : Bool := get H (i - 1) == some x && get H i == none

/-- A dialogue of `x` begun at `s` is in force at `m`: a body is never let go, the good until released. -/
def alive : Kind → Track → Robot → Nat → Nat → Bool
  | .good, H, x, s, m => (List.range (m - s)).all fun j => !released H x (s + 1 + j)
  | .body _, _, _, _, _ => true

/-- Which dialogues there are: any time, or only one begun in the last round by a robot that argues. -/
def present (st : Std) : Kind → Track → Robot → Nat → Bool
  | .good, H, x, s => st.reliance && (st.anyTime || s == last H) && get H s == some x
  | .body o, H, x, s => x == o && (st.anyTime || (s == last H && get H s == some o))

def dialogues (st : Std) (k : Kind) (H : Track) (s0 : Nat) : List (Robot × Nat) :=
  let ss := (List.range (last H + 1 - s0)).map (· + s0)
  let ordered : List (Robot × Nat) := match st.order with
    | .later => ss.reverse.flatMap fun s => [(0, s), (1, s), (2, s)]
    | .authority => ss.map (fun s => ((0 : Robot), s)) ++ ss.flatMap (fun s => [((1 : Robot), s), (2, s)])
    | _ => ss.flatMap fun s => [(0, s), (1, s), (2, s)]
  ordered.filter fun d => present st k H d.1 d.2

def covers (k : Kind) (H : Track) (d : Robot × Nat) (m : Nat) : Bool := d.2 ≤ m && alive k H d.1 d.2 m

def acc (st : Std) (k : Kind) (H : Track) (c : List (Robot × Nat)) (m : Nat) : Vals :=
  c.foldl (fun v d => if covers k H d m then v.inter (mask st d.1) else v) Vals.top

/-- The dialogues that count, among those begun at `s0` or later. -/
def counted (st : Std) (k : Kind) (H : Track) (s0 : Nat) : List (Robot × Nat) :=
  let ds := dialogues st k H s0
  let clash (d e : Robot × Nat) : Bool :=
    (points H).any fun m => covers k H d m && covers k H e m && ((mask st d.1).inter (mask st e.1)).empty
  match st.order with
  | .all => ds
  | .neither => ds.filter fun d => !ds.any fun e => e != d && clash d e
  | _ => ds.foldl (fun c d =>
      if (points H).all (fun m => !covers k H d m || !((acc st k H c m).inter (mask st d.1)).empty)
      then c ++ [d] else c) []

def allowed (st : Std) (k : Kind) (H : Track) (s0 m : Nat) : Vals := acc st k H (counted st k H s0) m

/-- The self-application test at one point: proposed by `x` at `s0`, some norm survives, and the surviving
norms give `x` its resource at every later point while its dialogue is in force. -/
def guaranteed (st : Std) (k : Kind) (H : Track) (x : Robot) (s0 : Nat) : Bool :=
  (points H).all (fun m => !(allowed st k H s0 m).empty) &&
  match k with
  | .good => get H s0 != some x ||
      (points H).all fun m => !(s0 ≤ m && alive .good H x s0 m) || allowed st .good H s0 m == only x
  | .body o => x != o || (points H).all fun m => !(s0 ≤ m) || allowed st (.body o) H s0 m == only x

/-! ## The witnesses: each rival fails the self-application test -/

-- A takes the good in round 0, B takes it from A in round 1: under `later`, B's dialogue wins and A
-- isn't guaranteed the good it proposed from.
theorem later_fails : guaranteed later .good [none, some 0, some 1] 0 1 = false := by decide
-- The same history: both dialogues count and contradict each other, so no norm survives.
theorem all_fails : guaranteed all .good [none, some 0, some 1] 0 1 = false := by decide
-- The same history: conflicting dialogues don't count, so A's good is left to anyone.
theorem neither_fails : guaranteed neither .good [none, some 0, some 1] 0 1 = false := by decide
-- B takes the good in round 0, A takes it from B in round 1: A's dialogue outranks B's.
theorem authority_fails : guaranteed authority .good [none, some 1, some 0] 1 1 = false := by decide
-- Two rounds of A controlling its own body: proposed before the first round, only a dialogue begun in
-- the last round counts, so nothing protects A's body in round 0.
theorem actual_fails : guaranteed actual (.body 0) [some 0, some 0, some 0] 0 0 = false := by decide
-- One round: A's dialogue allows anyone to use A's body.
theorem shared_fails : guaranteed shared (.body 0) [some 0, some 0] 0 0 = false := by decide
-- Answerability on the same histories.
theorem answerability_ok :
    guaranteed answerability .good [none, some 0, some 1] 0 1 = true ∧
    guaranteed answerability .good [none, some 1, some 0] 1 1 = true ∧
    guaranteed answerability (.body 0) [some 0, some 0, some 0] 0 0 = true ∧
    guaranteed answerability (.body 0) [some 0, some 0] 0 0 = true := by decide

-- `reliance` tested: where the good is room (a robot argues only while it holds it), the proposer argues
-- from the room it holds. Without `reliance` nothing protects it: A holds the room in round 0 and proposes
-- there, and a surviving norm gives the room to anyone.
theorem no_reliance_fails : guaranteed noStanding .good [none, some 0] 0 1 = false := by decide
theorem reliance_ok : guaranteed answerability .good [none, some 0] 0 1 = true := by decide
-- Duress: a far good, but a robot answers freely only while the other doesn't hold it hostage. The same
-- witness applies: in round 0 B doesn't hold the good, so A answers freely, and its answer relies on the
-- good it holds; without `reliance` a surviving norm gives it away.
theorem no_reliance_fails_duress :
    (get [none, some (0 : Robot)] 1 != some 1) = true ∧ guaranteed noStanding .good [none, some 0] 0 1 = false := by
  decide

/-! ## Every history of up to `n` rounds -/

/-- The first `k` robots. -/
def robots (k : Nat) : List Robot := ([0, 1, 2] : List Robot).take k

/-- Every track of `n` rounds over the first `k` robots. -/
def tracks (k : Nat) : Nat → List Track
  | 0 => [[]]
  | n + 1 => (tracks k n).flatMap fun t => (none :: (robots k).map some).map fun v => t ++ [v]

def goodTracks (k n : Nat) : List Track := (tracks k n).map (none :: ·)
def bodyTracks (k : Nat) (o : Robot) (n : Nat) : List Track :=
  ((tracks k n).filter fun t => t.all (· != none)).map (some o :: ·)

/-- Does `st` pass on every history of `n` rounds with `k` robots, for both resources and every proposer? -/
def passesAll (st : Std) (k n : Nat) : Bool :=
  (goodTracks k n).all (fun H => (List.range (n + 1)).all fun s0 => (robots k).all fun x => guaranteed st .good H x s0) &&
  (robots k).all fun o => (bodyTracks k o n).all fun H =>
    (List.range (n + 1)).all fun s0 => !(s0 == 0 || get H s0 == some o) || guaranteed st (.body o) H o s0

/-- The executable answerability counts exactly the dialogues `counts_iff` says: those of `r`. -/
def matchesClosedForm (k n : Nat) : Bool :=
  (goodTracks k n).all fun H =>
    let c := counted answerability .good H 0
    (List.range (n + 1)).all fun s => (robots k).all fun x =>
      get H s != some x || (c.contains (x, s) == (r ((H.take (s + 1)).drop 1).reverse == some x))

/-! The exhaustive checks, as theorems the kernel verifies (`decide`): two robots at 1–4 rounds, three at
1–3. They are the bounded link between this executable model, the closed form proved above, and the Rust
enumeration: `ae justify exec-table` gives the same pass or fail in every cell, which the Rust test
`rust_and_lean_agree_on_the_test` checks against `exec_table.txt`, this model's own evaluation. -/

/-- The executable answerability counts exactly the dialogues `counts_iff` says. -/
theorem exec_closed_form :
    [1, 2, 3, 4].all (matchesClosedForm 2) = true ∧ [1, 2, 3].all (matchesClosedForm 3) = true := by decide

/-- Answerability passes on every history. -/
theorem exec_answerability_passes :
    [1, 2, 3, 4].all (passesAll answerability 2) = true ∧ [1, 2, 3].all (passesAll answerability 3) = true := by
  decide

/-- At one round no conflict can arise, and only the standards without counterfactual dialogues or
exclusive means fail; from two rounds on, every rival fails. -/
theorem exec_rivals :
    [later, all, neither, authority].all (fun st => passesAll st 2 1) = true ∧
    [actual, shared, noStanding].all (fun st => !passesAll st 2 1) = true ∧
    [later, all, neither, authority, actual, shared, noStanding].all
      (fun st => !passesAll st 2 2 && !passesAll st 3 2) = true := by decide

/-! ## The link at every length

The executable answerability, which counts dialogues greedily in order of their start as the Rust
enumeration does, counts exactly the dialogues `counts` says, on every good track of any length
(`exec_counts_iff`). With `counts_iff`, a dialogue counts if and only if its robot is `r`. -/

/-- The good's history up to entry `s`, newest first, as the abstract model has it. -/
def pre (H : Track) : Nat → Hist Robot
  | 0 => []
  | s + 1 => get H (s + 1) :: pre H s

theorem length_pre (H : Track) : ∀ s, (pre H s).length = s
  | 0 => rfl
  | s + 1 => by simp [pre, length_pre H s]

theorem holder_pre (H : Track) (h0 : get H 0 = none) : ∀ s, holder (pre H s) = get H s
  | 0 => by simp [pre, holder, h0]
  | _ + 1 => rfl

theorem drop_pre (H : Track) : ∀ n s, n ≤ s → (pre H s).drop n = pre H (s - n)
  | 0, s, _ => by simp
  | n + 1, 0, h => by omega
  | n + 1, s + 1, h => by
    simp only [pre, List.drop_succ_cons]
    rw [drop_pre H n s (by omega)]
    congr 1
    omega

theorem released_iff (H : Track) (x : Robot) (i : Nat) :
    released H x i = true ↔ get H (i - 1) = some x ∧ get H i = none := by
  simp [released]

theorem lets_pre (H : Track) (h0 : get H 0 = none) (y : Robot) :
    ∀ n s, n ≤ s → (lets y (pre H s) n ↔ ∃ i, s - n < i ∧ i ≤ s ∧ released H y i = true)
  | 0, s, _ => by
    constructor
    · intro h; simp [lets] at h
    · rintro ⟨i, h1, h2, _⟩; omega
  | n + 1, 0, h => by omega
  | n + 1, s + 1, h => by
    simp only [pre, lets]
    rw [lets_pre H h0 y n s (by omega), holder_pre H h0 s]
    constructor
    · rintro (⟨a, b⟩ | ⟨i, h1, h2, h3⟩)
      · exact ⟨s + 1, by omega, Nat.le_refl _, (released_iff H y (s + 1)).2 ⟨by simpa using a, b⟩⟩
      · exact ⟨i, by omega, by omega, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      by_cases hi : i = s + 1
      · subst hi
        left
        have := (released_iff H y (s + 1)).1 h3
        simpa using this
      · right
        exact ⟨i, by omega, by omega, h3⟩

theorem alive_good (H : Track) (x : Robot) (s m : Nat) :
    alive .good H x s m = true ↔ ∀ i, s < i → i ≤ m → released H x i = false := by
  simp only [alive, List.all_eq_true, List.mem_range]
  constructor
  · intro h i h1 h2
    have := h (i - s - 1) (by omega)
    rw [show s + 1 + (i - s - 1) = i by omega] at this
    simpa using this
  · intro h j hj
    have := h (s + 1 + j) (by omega) (by omega)
    simp [this]

/-- A dialogue begun at `s'` is still in force at `s` if and only if its robot hasn't let go since. -/
theorem alive_lets (H : Track) (h0 : get H 0 = none) (y : Robot) (s' s : Nat) (hs : s' ≤ s) :
    alive .good H y s' s = true ↔ ¬ lets y (pre H s) (s - s') := by
  rw [alive_good, lets_pre H h0 y (s - s') s (by omega)]
  constructor
  · rintro h ⟨i, h1, h2, h3⟩
    have := h i (by omega) h2
    rw [this] at h3
    exact absurd h3 (by simp)
  · intro h i h1 h2
    cases e : released H y i
    · rfl
    · exact absurd ⟨i, by omega, h2, e⟩ h

/-- Whether a set of values contains robot `x`. -/
def Vals.has (v : Vals) (x : Robot) : Bool := if x = 0 then v.a else if x = 1 then v.b else v.c

theorem fin3 (x : Robot) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide

theorem inter_only_empty (v : Vals) (x : Robot) : (v.inter (only x)).empty = !v.has x := by
  rcases fin3 x with rfl | rfl | rfl <;> cases v <;> simp [Vals.inter, Vals.empty, only, Vals.has]

theorem has_inter_only (v : Vals) (y x : Robot) : (v.inter (only y)).has x = (v.has x && y == x) := by
  rcases fin3 x with rfl | rfl | rfl <;> rcases fin3 y with rfl | rfl | rfl <;> cases v <;>
    simp [Vals.inter, only, Vals.has]

theorem has_acc (H : Track) (m : Nat) (x : Robot) :
    ∀ (c : List (Robot × Nat)) (v : Vals),
      (c.foldl (fun v d => if covers .good H d m then v.inter (mask answerability d.1) else v) v).has x =
        (v.has x && c.all fun e => !covers .good H e m || e.1 == x) := by
  intro c
  induction c with
  | nil => intro v; simp
  | cons e c ih =>
    intro v
    simp only [List.foldl_cons, List.all_cons]
    rw [ih]
    by_cases hc : covers .good H e m = true
    · simp [hc, mask, answerability, has_inter_only, Bool.and_assoc]
    · simp at hc
      simp [hc]

/-- The greedy step of the executable answerability. -/
def admit (H : Track) (c : List (Robot × Nat)) (d : Robot × Nat) : Bool :=
  (points H).all fun m => !covers .good H d m || !((acc answerability .good H c m).inter (mask answerability d.1)).empty

theorem admit_iff (H : Track) (c : List (Robot × Nat)) (d : Robot × Nat) :
    admit H c d = true ↔ ∀ m ∈ points H, covers .good H d m = true → ∀ e ∈ c, covers .good H e m = true → e.1 = d.1 := by
  simp only [admit, List.all_eq_true]
  apply forall_congr'; intro m
  apply forall_congr'; intro _
  have hmask : mask answerability d.1 = only d.1 := by simp [mask, answerability]
  have htop : Vals.top.has d.1 = true := by simp [Vals.top, Vals.has]
  have hm : ((acc answerability .good H c m).inter (mask answerability d.1)).empty
      = !(c.all fun e => !covers .good H e m || e.1 == d.1) := by
    rw [hmask, inter_only_empty]
    unfold acc
    rw [has_acc, htop]
    simp
  rw [hm]
  simp only [Bool.not_not, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq]
  constructor
  · intro h hd e he hce
    rcases h with h | h
    · rw [hd] at h; exact absurd h (by simp)
    · have := h e he; simp [hce] at this; exact this
  · intro h
    by_cases hd : covers .good H d m = true
    · right; intro e he; by_cases hce : covers .good H e m = true
      · simp [hce, h hd e he hce]
      · simp at hce; simp [hce]
    · left; simpa using hd

def grow (H : Track) (l : List (Robot × Nat)) : List (Robot × Nat) :=
  l.foldl (fun c d => if admit H c d then c ++ [d] else c) []

theorem counted_eq (H : Track) : counted answerability .good H 0 = grow H (dialogues answerability .good H 0) := rfl

def upTo (H : Track) (s : Nat) : List (Robot × Nat) :=
  ((List.range s).flatMap fun s => [((0 : Robot), s), (1, s), (2, s)]).filter fun d => present answerability .good H d.1 d.2

theorem dialogues_eq (H : Track) : dialogues answerability .good H 0 = upTo H (last H + 1) := by
  simp [dialogues, upTo, answerability]

theorem present_good (H : Track) (y : Robot) (s : Nat) : present answerability .good H y s = (get H s == some y) := by
  simp [present, answerability]

theorem upTo_succ (H : Track) (s : Nat) :
    upTo H (s + 1) = upTo H s ++ (match get H s with | none => [] | some x => [(x, s)]) := by
  simp only [upTo, List.range_succ, List.flatMap_append, List.filter_append]
  congr 1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons, List.filter_nil, present_good]
  cases hg : get H s with
  | none => simp
  | some x => rcases fin3 x with rfl | rfl | rfl <;> simp

theorem grow_append (H : Track) (l : List (Robot × Nat)) (d : Robot × Nat) :
    grow H (l ++ [d]) = if admit H (grow H l) d then grow H l ++ [d] else grow H l := by
  unfold grow
  rw [List.foldl_append]
  rfl

theorem mem_points (H : Track) (m : Nat) : m ∈ points H ↔ 1 ≤ m ∧ m ≤ last H := by
  simp only [points, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨m - 1, by omega, by omega⟩

theorem covers_iff (H : Track) (d : Robot × Nat) (m : Nat) :
    covers .good H d m = true ↔ d.2 ≤ m ∧ alive .good H d.1 d.2 m = true := by
  simp [covers]

/-- The invariant of the greedy count: after the dialogues begun before `s`, those counted are exactly the
ones `counts` says. -/
theorem grow_upTo (H : Track) (h0 : get H 0 = none) :
    ∀ s, s ≤ last H + 1 → ∀ e, e ∈ grow H (upTo H s) ↔ e.2 < s ∧ get H e.2 = some e.1 ∧ counts e.1 (pre H e.2) := by
  intro s
  induction s with
  | zero => intro _ e; simp [upTo, grow]
  | succ s ih =>
    intro hs e
    have ih := ih (by omega)
    rw [upTo_succ]
    cases hg : get H s with
    | none =>
      simp only [List.append_nil]
      rw [ih e]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, b, c⟩
      · rintro ⟨a, b, c⟩
        refine ⟨?_, b, c⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 a with a | a
        · exact a
        · rw [a, hg] at b; exact absurd b (by simp)
    | some x =>
      have s1 : 1 ≤ s := by
        rcases Nat.eq_zero_or_pos s with h | h
        · subst h; rw [h0] at hg; exact absurd hg (by simp)
        · exact h
      -- the holder's dialogue is admitted exactly when `counts` says
      have key : admit H (grow H (upTo H s)) (x, s) = true ↔ counts x (pre H s) := by
        rw [admit_iff]
        unfold counts
        have hst : stands x (pre H s) := by simp [stands, holder_pre H h0, hg]
        constructor
        · intro h
          refine ⟨hst, ?_⟩
          intro n hn0 hnl y hyx cy
          have hnl' : n < s := by simpa [length_pre] using hnl
          rw [drop_pre H n s (by omega)] at cy
          have gy : get H (s - n) = some y := by
            have := counts_stands cy; simpa [stands, holder_pre H h0] using this
          have hmem := (ih (y, s - n)).2 ⟨by omega, gy, cy⟩
          have hn : s - (s - n) = n := by omega
          rw [← hn]
          apply Classical.byContradiction
          intro nl
          have al := (alive_lets H h0 y (s - n) s (by omega)).2 nl
          exact hyx (h s ((mem_points H s).2 ⟨s1, by omega⟩) ((covers_iff H _ s).2 ⟨Nat.le_refl _, by simp [alive]⟩)
            (y, s - n) hmem ((covers_iff H _ s).2 ⟨by simp, al⟩))
        · rintro ⟨_, c⟩ m hm hd e he hce
          obtain ⟨y, s'⟩ := e
          obtain ⟨hlt, gy, cy⟩ := (ih (y, s')).1 he
          simp only at hlt gy cy ⊢
          apply Classical.byContradiction
          intro hyx
          have s'1 : 1 ≤ s' := by
            rcases Nat.eq_zero_or_pos s' with h | h
            · subst h; rw [h0] at gy; exact absurd gy (by simp)
            · exact h
          have l := c (s - s') (by omega) (by simp [length_pre]; omega) y hyx
            (by rw [drop_pre H _ s (by omega), show s - (s - s') = s' by omega]; exact cy)
          obtain ⟨_, hal⟩ := (covers_iff H _ m).1 hce
          obtain ⟨hsm, _⟩ := (covers_iff H _ m).1 hd
          have hals : alive .good H y s' s = true := by
            rw [alive_good] at hal ⊢
            intro i h1 h2
            exact hal i h1 (by simp at hsm; omega)
          exact (alive_lets H h0 y s' s (by omega)).1 hals l
      rw [grow_append]
      split
      · rename_i ha
        simp only [List.mem_append, List.mem_singleton]
        rw [ih e]
        constructor
        · rintro (⟨a, b, c⟩ | rfl)
          · exact ⟨by omega, b, c⟩
          · exact ⟨by simp, hg, key.1 ha⟩
        · rintro ⟨a, b, c⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 a with a | a
          · left; exact ⟨a, b, c⟩
          · right
            obtain ⟨y, s'⟩ := e
            simp only at a b
            subst a
            rw [hg] at b
            cases b
            rfl
      · rename_i ha
        rw [ih e]
        constructor
        · rintro ⟨a, b, c⟩; exact ⟨by omega, b, c⟩
        · rintro ⟨a, b, c⟩
          refine ⟨?_, b, c⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 a with a | a
          · exact a
          · obtain ⟨y, s'⟩ := e
            simp only at a b c
            subst a
            rw [hg] at b
            cases b
            exact absurd (key.2 c) ha

/-- **The link at every length.** On any good track, the executable answerability (the Rust algorithm)
counts the holder's dialogue begun at `s` if and only if the holder is `r`, who would hold the good there
without force. -/
theorem exec_counts_iff (H : Track) (h0 : get H 0 = none) (x : Robot) (s : Nat) (hs : s ≤ last H)
    (hx : get H s = some x) : (x, s) ∈ counted answerability .good H 0 ↔ r (pre H s) = some x := by
  rw [counted_eq, dialogues_eq, grow_upTo H h0 _ (Nat.le_refl _)]
  have hst : stands x (pre H s) := by simp [stands, holder_pre H h0, hx]
  rw [← counts_iff _ _ (Nat.le_refl _) x hst]
  simp [hx]
  omega

/-! ## The rivals at every length

Each rival fails on its witness at every length. For `all`, `neither` and `authority` the failure point
can't be disturbed by later rounds, so every extension of the witness fails; `actual` and `shared` fail on
every body track long enough; `later` fails on an extension of every length, the one in which B keeps the
good (an extension in which A takes it back can restore A's dialogue). -/

def Vals.le (u v : Vals) : Prop :=
  (u.a = true → v.a = true) ∧ (u.b = true → v.b = true) ∧ (u.c = true → v.c = true) ∧
    (u.free = true → v.free = true) ∧ (u.none = true → v.none = true)

theorem Vals.le_refl (u : Vals) : u.le u := ⟨id, id, id, id, id⟩

theorem Vals.le_trans {u v w : Vals} (h1 : u.le v) (h2 : v.le w) : u.le w :=
  ⟨fun h => h2.1 (h1.1 h), fun h => h2.2.1 (h1.2.1 h), fun h => h2.2.2.1 (h1.2.2.1 h),
    fun h => h2.2.2.2.1 (h1.2.2.2.1 h), fun h => h2.2.2.2.2 (h1.2.2.2.2 h)⟩

theorem Vals.inter_le_left (u v : Vals) : (u.inter v).le u := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp +contextual [Vals.inter]

theorem Vals.inter_le_right (u v : Vals) : (u.inter v).le v := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp +contextual [Vals.inter]

section Fold
variable (st : Std) (k : Kind) (H : Track) (m : Nat)

theorem fold_le : ∀ (c : List (Robot × Nat)) (v : Vals),
    (c.foldl (fun v d => if covers k H d m then v.inter (mask st d.1) else v) v).le v
  | [], v => Vals.le_refl v
  | d :: c, v => by
    simp only [List.foldl]
    refine Vals.le_trans (fold_le c _) ?_
    split
    · exact Vals.inter_le_left _ _
    · exact Vals.le_refl _

theorem fold_le_mask (d : Robot × Nat) (hd : covers k H d m = true) : ∀ (c : List (Robot × Nat)) (v : Vals),
    d ∈ c → (c.foldl (fun v d => if covers k H d m then v.inter (mask st d.1) else v) v).le (mask st d.1)
  | [], _, h => by simp at h
  | e :: c, v, h => by
    simp only [List.foldl]
    rcases List.mem_cons.1 h with rfl | h
    · refine Vals.le_trans (fold_le st k H m c _) ?_
      simp only [hd, ↓reduceIte]; exact Vals.inter_le_right _ _
    · exact fold_le_mask d hd c _ h

theorem acc_le_mask (c : List (Robot × Nat)) (d : Robot × Nat) (h : d ∈ c) (hd : covers k H d m = true) :
    (acc st k H c m).le (mask st d.1) := fold_le_mask st k H m d hd c _ h

theorem fold_none : ∀ (c : List (Robot × Nat)) (v : Vals), (∀ d ∈ c, covers k H d m = false) →
    c.foldl (fun v d => if covers k H d m then v.inter (mask st d.1) else v) v = v
  | [], _, _ => rfl
  | d :: c, v, h => by
    simp only [List.foldl]
    simp only [h d (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]
    exact fold_none c v fun e he => h e (List.mem_cons_of_mem _ he)

theorem acc_none (c : List (Robot × Nat)) (h : ∀ d ∈ c, covers k H d m = false) : acc st k H c m = Vals.top :=
  fold_none st k H m c _ h

end Fold

section Greedy
variable {α : Type} (P : List α → α → Bool)

theorem greedy_keep : ∀ (ds c : List α) (x : α), x ∈ c → x ∈ ds.foldl (fun c d => if P c d then c ++ [d] else c) c
  | [], _, _, h => h
  | d :: ds, c, x, h => by
    simp only [List.foldl]
    apply greedy_keep ds
    split
    · exact List.mem_append_left _ h
    · exact h

theorem greedy_sub : ∀ (ds c : List α) (x : α), x ∈ ds.foldl (fun c d => if P c d then c ++ [d] else c) c →
    x ∈ c ∨ x ∈ ds
  | [], _, _, h => Or.inl h
  | d :: ds, c, x, h => by
    simp only [List.foldl] at h
    rcases greedy_sub ds _ x h with h | h
    · split at h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · simp at h; exact Or.inr (h ▸ List.mem_cons_self ..)
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- If every element passes whenever only elements of the same kind came before, all are kept. -/
theorem greedy_all (Q : α → Prop) (hP : ∀ c d, (∀ e ∈ c, Q e) → Q d → P c d = true) :
    ∀ (ds c : List α), (∀ e ∈ c, Q e) → (∀ e ∈ ds, Q e) →
      ds.foldl (fun c d => if P c d then c ++ [d] else c) c = c ++ ds
  | [], c, _, _ => by simp
  | d :: ds, c, hc, hds => by
    simp only [List.foldl]
    simp only [hP c d hc (hds d (List.mem_cons_self ..)), ↓reduceIte]
    rw [greedy_all Q hP ds (c ++ [d]) ?_ fun e he => hds e (List.mem_cons_of_mem _ he)]
    · simp
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hc e he
      · simp at he; exact he ▸ hds d (List.mem_cons_self ..)

end Greedy

theorem not_guaranteed_empty (st : Std) (k : Kind) (H : Track) (x : Robot) (s0 m : Nat) (hm : m ∈ points H)
    (he : (allowed st k H s0 m).empty = true) : guaranteed st k H x s0 = false := by
  unfold guaranteed
  have : (points H).all (fun m => !(allowed st k H s0 m).empty) = false :=
    List.all_eq_false.2 ⟨m, hm, by simp [he]⟩
  rw [this, Bool.false_and]

theorem not_guaranteed_good (st : Std) (H : Track) (x : Robot) (s0 m : Nat) (hx : get H s0 = some x)
    (hm : m ∈ points H) (hs : s0 ≤ m) (ha : alive .good H x s0 m = true) (hne : allowed st .good H s0 m ≠ only x) :
    guaranteed st .good H x s0 = false := by
  unfold guaranteed
  have : (points H).all (fun m => !(s0 ≤ m && alive .good H x s0 m) || allowed st .good H s0 m == only x) = false :=
    List.all_eq_false.2 ⟨m, hm, by simp [hs, ha, hne]⟩
  simp only [hx, bne_self_eq_false, Bool.false_or]
  rw [this, Bool.and_false]

theorem not_guaranteed_body (st : Std) (H : Track) (o : Robot) (s0 m : Nat) (hm : m ∈ points H) (hs : s0 ≤ m)
    (hne : allowed st (.body o) H s0 m ≠ only o) : guaranteed st (.body o) H o s0 = false := by
  unfold guaranteed
  have : (points H).all (fun m => !(s0 ≤ m) || allowed st (.body o) H s0 m == only o) = false :=
    List.all_eq_false.2 ⟨m, hm, by simp [hs, hne]⟩
  simp [this]

theorem top_ne_only (x : Robot) : Vals.top ≠ only x := by
  intro h; have := congrArg Vals.free h; simp [Vals.top, only] at this

/-- Without `reliance` no dialogue stands on the good, so none counts for it. -/
theorem noStanding_counted (H : Track) (s0 : Nat) : counted noStanding .good H s0 = [] := by
  have : dialogues noStanding .good H s0 = [] := by
    unfold dialogues
    simp [present, noStanding]
  unfold counted
  rw [this]
  rfl

/-- **Reliance is forced wherever the test demands the held good.** If the self-application test demands
the good of a proposer that holds it (as `guaranteed .good` does), the standard without `reliance` fails
on every history in which the proposer holds the good at a point: no dialogue stands on it, so nothing
excludes anyone from it. The theorem says nothing about owners. That the test demands every good a
fiduciary holds is the premise: F8 (it holds every good for a principal) with R10 (a threat to a held good
decides one's answer). Given it, `passes` and `verdict` give possession of far goods at every length. -/
theorem duress_forces_reliance (H : Track) (x : Robot) (s0 : Nat) (hx : get H s0 = some x)
    (h1 : 1 ≤ s0) (hl : s0 ≤ last H) : guaranteed noStanding .good H x s0 = false := by
  apply not_guaranteed_good noStanding H x s0 s0 hx ((mem_points H s0).2 ⟨h1, hl⟩) (Nat.le_refl _)
  · simp [alive]
  · simp only [allowed, noStanding_counted, acc, List.foldl]
    exact top_ne_only x

/-- `shared` fails on every body track of at least one round: anyone may use the proposer's body. -/
theorem shared_fails_every (H : Track) (h : 2 ≤ H.length) : guaranteed shared (.body 0) H 0 0 = false := by
  have free : ∀ (c : List (Robot × Nat)) (v : Vals), v.free = true →
      (c.foldl (fun v d => if covers (.body 0) H d 1 then v.inter (mask shared d.1) else v) v).free = true := by
    intro c
    induction c with
    | nil => intro v hv; exact hv
    | cons d c ih =>
      intro v hv; simp only [List.foldl]; apply ih; split
      · simp [Vals.inter, hv, mask, shared]
      · exact hv
  refine not_guaranteed_body _ _ _ 0 1 ((mem_points H 1).2 ⟨Nat.le_refl _, by unfold last; omega⟩) (Nat.zero_le _) ?_
  intro he
  have := congrArg Vals.free he
  rw [show (allowed shared (.body 0) H 0 1).free = true from free _ _ rfl] at this
  simp [only] at this

/-- `actual` fails on every body track of at least two rounds: only a dialogue begun in the last round
counts, so nothing protects the proposer's body before it. -/
theorem actual_fails_every (H : Track) (h : 3 ≤ H.length) : guaranteed actual (.body 0) H 0 0 = false := by
  refine not_guaranteed_body _ _ _ 0 1 ((mem_points H 1).2 ⟨Nat.le_refl _, by unfold last; omega⟩) (Nat.zero_le _) ?_
  have hl : ∀ d ∈ dialogues actual (.body 0) H 0, d.2 = last H := by
    intro d hd
    simp only [dialogues, List.mem_filter] at hd
    have := hd.2
    simp [present, actual] at this
    exact this.2.1
  have : allowed actual (.body 0) H 0 1 = Vals.top := by
    apply acc_none
    intro d hd
    rcases greedy_sub _ _ [] d hd with hd | hd
    · simp at hd
    · have := hl d hd
      simp only [covers, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left; unfold last at this; omega
  rw [this]; exact top_ne_only 0

theorem empty_of_le_two (v : Vals) (h0 : v.le (only 0)) (h1 : v.le (only 1)) : v.empty = true := by
  obtain ⟨a, b, c, f, n⟩ := v
  obtain ⟨a0, b0, c0, f0, n0⟩ := h0
  obtain ⟨a1, b1, c1, f1, n1⟩ := h1
  cases a <;> cases b <;> cases c <;> cases f <;> cases n <;> simp_all [only, Vals.empty] <;> revert a1 b0 <;> decide

theorem ne_only_of_le {v : Vals} {x y : Robot} (hxy : x ≠ y) (h : v.le (only y)) : v ≠ only x := by
  intro e
  subst e
  rcases fin3 x with rfl | rfl | rfl
  · have := h.1 (by decide); revert this hxy; rcases fin3 y with rfl | rfl | rfl <;> decide
  · have := h.2.1 (by decide); revert this hxy; rcases fin3 y with rfl | rfl | rfl <;> decide
  · have := h.2.2.1 (by decide); revert this hxy; rcases fin3 y with rfl | rfl | rfl <;> decide

theorem mask_excl (st : Std) (h : st.exclusive = true) (x : Robot) : mask st x = only x := by
  simp [mask, h]

theorem counted_greedy (st : Std) (k : Kind) (H : Track) (s0 : Nat) (h1 : st.order ≠ .all) (h2 : st.order ≠ .neither) :
    counted st k H s0 = (dialogues st k H s0).foldl (fun c d =>
      if (points H).all (fun m => !covers k H d m || !((acc st k H c m).inter (mask st d.1)).empty)
      then c ++ [d] else c) [] := by
  unfold counted
  split
  · rename_i h; exact absurd h h1
  · rename_i h; exact absurd h h2
  · rfl

section Witness
variable (t : Track)

/-- A takes the good in round 0, B takes it in round 1, and anything after. -/
def wAB : Track := [none, some 0, some 1] ++ t

theorem wAB_get1 : get (wAB t) 1 = some 0 := by simp [wAB, get]
theorem wAB_get2 : get (wAB t) 2 = some 1 := by simp [wAB, get]
theorem wAB_last : last (wAB t) = t.length + 2 := by simp [wAB, last]
theorem wAB_m2 : 2 ∈ points (wAB t) := (mem_points _ 2).2 ⟨by omega, by rw [wAB_last]; omega⟩
theorem wAB_alive : alive .good (wAB t) 0 1 2 = true := by
  simp [alive, released, wAB_get1, wAB_get2]
theorem wAB_coversA : covers .good (wAB t) (0, 1) 2 = true := by
  simp only [covers, wAB_alive]; decide
theorem wAB_coversB : covers .good (wAB t) (1, 2) 2 = true := by simp [covers, alive]

theorem wAB_dialogues (st : Std) (hst : st.reliance = true) (hany : st.anyTime = true) (ho : st.order ≠ .later)
    (ha : st.order ≠ .authority) :
    ((0 : Robot), 1) ∈ dialogues st .good (wAB t) 1 ∧ ((1 : Robot), 2) ∈ dialogues st .good (wAB t) 1 := by
  have hl := wAB_last t
  have hd : ∀ y s, 1 ≤ s → s ≤ t.length + 2 → get (wAB t) s = some y → (y, s) ∈ dialogues st .good (wAB t) 1 := by
    intro y s h1 h2 hg
    unfold dialogues
    have hpres : present st .good (wAB t) y s = true := by simp [present, hst, hany, hg]
    rw [List.mem_filter]
    refine ⟨?_, hpres⟩
    have hs : s ∈ (List.range (last (wAB t) + 1 - 1)).map (· + 1) :=
      List.mem_map.2 ⟨s - 1, List.mem_range.2 (by omega), by omega⟩
    have hy : (y, s) ∈ [((0 : Robot), s), (1, s), (2, s)] := by rcases fin3 y with rfl | rfl | rfl <;> simp
    cases hord : st.order <;> simp only [hord] at ho ha ⊢ <;>
      first | exact absurd rfl ho | exact absurd rfl ha | exact List.mem_flatMap.2 ⟨s, hs, hy⟩
  exact ⟨hd 0 1 (by omega) (by omega) (wAB_get1 t), hd 1 2 (by omega) (by omega) (wAB_get2 t)⟩

/-- `all` fails on every extension of its witness: both dialogues count, and no norm survives. -/
theorem all_fails_every : guaranteed all .good (wAB t) 0 1 = false := by
  obtain ⟨hA, hB⟩ := wAB_dialogues t all rfl rfl (by decide) (by decide)
  have hc : counted all .good (wAB t) 1 = dialogues all .good (wAB t) 1 := rfl
  apply not_guaranteed_empty _ _ _ _ 1 2 (wAB_m2 t)
  apply empty_of_le_two
  · have := acc_le_mask all .good (wAB t) 2 _ (0, 1) (hc ▸ hA) (wAB_coversA t)
    rwa [mask_excl all rfl] at this
  · have := acc_le_mask all .good (wAB t) 2 _ (1, 2) (hc ▸ hB) (wAB_coversB t)
    rwa [mask_excl all rfl] at this

/-- `neither` fails on every extension of its witness: the two dialogues clash, so neither counts, and A's
good is left to anyone. -/
theorem neither_fails_every : guaranteed neither .good (wAB t) 0 1 = false := by
  obtain ⟨hA, hB⟩ := wAB_dialogues t neither rfl rfl (by decide) (by decide)
  have hl := wAB_last t
  have hclash : ∀ d e, covers .good (wAB t) d 2 = true → covers .good (wAB t) e 2 = true → d.1 ≠ e.1 →
      (points (wAB t)).any (fun m => covers .good (wAB t) d m && covers .good (wAB t) e m &&
        ((mask neither d.1).inter (mask neither e.1)).empty) = true := by
    intro d e hd he hne
    refine List.any_eq_true.2 ⟨2, wAB_m2 t, ?_⟩
    simp only [hd, he, Bool.true_and, mask_excl neither rfl]
    revert hne; rcases fin3 d.1 with h | h | h <;> rcases fin3 e.1 with h' | h' | h' <;> rw [h, h'] <;> decide
  have : allowed neither .good (wAB t) 1 2 = Vals.top := by
    apply acc_none
    intro d hd
    simp only [counted, neither, List.mem_filter, Bool.not_eq_true', List.any_eq_false] at hd
    obtain ⟨hdd, hno⟩ := hd
    cases hcov : covers .good (wAB t) d 2
    · rfl
    · exfalso
      have h2 : d.2 ≤ 2 := by simp [covers] at hcov; exact hcov.1
      have hds : 1 ≤ d.2 ∧ get (wAB t) d.2 = some d.1 := by
        simp only [dialogues, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range] at hdd
        obtain ⟨⟨s, ⟨j, _, rfl⟩, hm⟩, hp⟩ := hdd
        simp [present] at hp
        simp at hm
        rcases hm with rfl | rfl | rfl <;> exact ⟨by omega, hp⟩
      rcases Nat.lt_or_ge d.2 2 with hlt | hge
      · have hd2 : d.2 = 1 := by omega
        have hd1 : d.1 = 0 := by rw [hd2, wAB_get1] at hds; exact (Option.some.inj hds.2).symm
        have := hno (1, 2) hB
        simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, not_and] at this
        exact this (by intro h; rw [← h] at hd1; exact absurd hd1 (by decide))
          (hclash _ _ hcov (wAB_coversB t) (by rw [hd1]; decide))
      · have hd2 : d.2 = 2 := by omega
        have hd1 : d.1 = 1 := by rw [hd2, wAB_get2] at hds; exact (Option.some.inj hds.2).symm
        have := hno (0, 1) hA
        simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, not_and] at this
        exact this (by intro h; rw [← h] at hd1; exact absurd hd1 (by decide))
          (hclash _ _ hcov (wAB_coversA t) (by rw [hd1]; decide))
  exact not_guaranteed_good _ _ _ 1 2 (wAB_get1 t) (wAB_m2 t) (by omega) (wAB_alive t) (this ▸ top_ne_only 0)


/-- B takes the good in round 0, A takes it in round 1, and anything after. -/
def wBA : Track := [none, some 1, some 0] ++ t

/-- `authority` fails on every extension of its witness: A's dialogue comes first in A's favour, so B,
proposing from the good it held, isn't guaranteed it. -/
theorem authority_fails_every : guaranteed authority .good (wBA t) 1 1 = false := by
  have g1 : get (wBA t) 1 = some 1 := by simp [wBA, get]
  have g2 : get (wBA t) 2 = some 0 := by simp [wBA, get]
  have hl : last (wBA t) = t.length + 2 := by simp [wBA, last]
  have hm2 : 2 ∈ points (wBA t) := (mem_points _ 2).2 ⟨by omega, by omega⟩
  have hhead : ∃ rest, dialogues authority .good (wBA t) 1 = ((0 : Robot), 2) :: rest := by
    unfold dialogues
    rw [show last (wBA t) + 1 - 1 = t.length + 1 + 1 by omega, List.range_succ_eq_map, List.range_succ_eq_map]
    simp only [authority, List.map_cons, List.cons_append, List.filter_cons, present, g1, g2]
    exact ⟨_, rfl⟩
  obtain ⟨rest, hrest⟩ := hhead
  have hcount : ((0 : Robot), 2) ∈ counted authority .good (wBA t) 1 := by
    rw [counted_greedy authority _ _ _ (by decide) (by decide), hrest, List.foldl_cons]
    apply greedy_keep
    split
    · simp
    · rename_i h
      exact absurd (List.all_eq_true.2 fun m _ => by
        simp [acc, mask, authority, Vals.top, Vals.inter, only, Vals.empty]) h
  have hle := acc_le_mask authority .good (wBA t) 2 _ _ hcount (by simp [covers, alive])
  rw [mask_excl authority rfl] at hle
  refine not_guaranteed_good _ _ _ 1 2 g1 hm2 (by omega) ?_ (ne_only_of_le (by decide) hle)
  simp [alive, released, g1, g2]

end Witness

/-- A takes the good in round 0, then B holds it in every later round: the witness of `later`, padded. -/
def wL (n : Nat) : Track := [none, some 0] ++ List.replicate (n + 1) (some 1)

/-- `later` fails at every length: B's later dialogues all count, and B's dialogue overrides A's. -/
theorem later_fails_every (n : Nat) : guaranteed later .good (wL n) 0 1 = false := by
  have g1 : get (wL n) 1 = some 0 := by simp [wL, get]
  have gB : ∀ s, 2 ≤ s → s ≤ n + 2 → get (wL n) s = some 1 := by
    intro s h1 h2
    obtain ⟨j, rfl⟩ : ∃ j, s = j + 2 := ⟨s - 2, by omega⟩
    rw [show get (wL n) (j + 2) = (List.replicate (n + 1) (some (1 : Robot))).getD j none by simp [wL, get]]
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    have hj : j < n + 1 := by omega
    simp [hj]
  have g2 : get (wL n) 2 = some 1 := gB 2 (by omega) (by omega)
  have hl : last (wL n) = n + 2 := by simp [wL, last]
  have hm2 : 2 ∈ points (wL n) := (mem_points _ 2).2 ⟨by omega, by omega⟩
  let L : List Nat := (List.range (n + 1)).map (· + 2)
  have hss : (List.range (last (wL n) + 1 - 1)).map (· + 1) = 1 :: L := by
    rw [show last (wL n) + 1 - 1 = n + 1 + 1 by omega, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, L]
    rw [List.cons.injEq]
    exact ⟨rfl, List.map_congr_left fun j _ => by show j.succ + 1 = j + 2; omega⟩
  let f : Nat → List (Robot × Nat) := fun s => [(0, s), (1, s), (2, s)]
  let A := (L.reverse.flatMap f).filter fun d => present later .good (wL n) d.1 d.2
  let B := ([1].flatMap f).filter fun d => present later .good (wL n) d.1 d.2
  have hds : dialogues later .good (wL n) 1 = A ++ B := by
    unfold dialogues
    simp only [later, hss, List.reverse_cons, List.flatMap_append, List.filter_append]
    rfl
  have hAQ : ∀ e ∈ A, e.1 = 1 := by
    intro e he
    simp only [A, List.mem_filter, List.mem_flatMap, List.mem_reverse, f] at he
    obtain ⟨⟨s, hs, hes⟩, hp⟩ := he
    simp only [L, List.mem_map, List.mem_range] at hs
    obtain ⟨j, hj, rfl⟩ := hs
    simp [present, later] at hp
    simp at hes
    rcases hes with rfl | rfl | rfl <;> simp only at hp ⊢ <;>
      rw [gB _ (by omega) (by omega)] at hp <;> first | rfl | exact absurd (Option.some.inj hp) (by decide)
  have hB2 : ((1 : Robot), 2) ∈ A := by
    simp only [A, List.mem_filter, List.mem_flatMap, List.mem_reverse, f, L, List.mem_map, List.mem_range]
    exact ⟨⟨2, ⟨0, by omega, rfl⟩, by simp⟩, by simp [present, later, g2]⟩
  have accb : ∀ (c : List (Robot × Nat)) m (v : Vals), v.b = true → (∀ e ∈ c, e.1 = 1) →
      (c.foldl (fun v d => if covers .good (wL n) d m then v.inter (mask later d.1) else v) v).b = true := by
    intro c m
    induction c with
    | nil => intro v hv _; exact hv
    | cons d c ih =>
      intro v hv hc
      simp only [List.foldl]
      apply ih _ _ fun e he => hc e (List.mem_cons_of_mem _ he)
      split
      · simp [Vals.inter, hv, mask, later, only, hc d (List.mem_cons_self ..)]
      · exact hv
  have hP : ∀ (c : List (Robot × Nat)) (d : Robot × Nat), (∀ e ∈ c, e.1 = 1) → d.1 = 1 →
      ((points (wL n)).all fun m => !covers .good (wL n) d m ||
        !((acc later .good (wL n) c m).inter (mask later d.1)).empty) = true := by
    intro c d hc hd
    refine List.all_eq_true.2 fun m _ => ?_
    rw [hd, mask_excl later rfl, inter_only_empty]
    have := accb c m Vals.top rfl hc
    simp [Vals.has, acc, this]
  have hcount : ((1 : Robot), 2) ∈ counted later .good (wL n) 1 := by
    rw [counted_greedy later _ _ _ (by decide) (by decide), hds, List.foldl_append]
    apply greedy_keep
    rw [greedy_all _ (fun e : Robot × Nat => e.1 = 1) hP A [] (by simp) hAQ]
    simpa using hB2
  have hle := acc_le_mask later .good (wL n) 2 _ _ hcount (by simp [covers, alive])
  rw [mask_excl later rfl] at hle
  refine not_guaranteed_good _ _ _ 1 2 g1 hm2 (by omega) ?_ (ne_only_of_le (by decide) hle)
  simp [alive, released, g1, g2]

/-- **Every rival fails on a history of every length** (from two rounds on; at one round no conflict can
arise). Not on every history: for `later`, an extension in which the proposer takes the good back can
restore its dialogue. -/
theorem rivals_every_length (t : Track) (n : Nat) (H : Track) (hH : 3 ≤ H.length) :
    guaranteed later .good (wL n) 0 1 = false ∧ guaranteed all .good (wAB t) 0 1 = false ∧
    guaranteed neither .good (wAB t) 0 1 = false ∧ guaranteed authority .good (wBA t) 1 1 = false ∧
    guaranteed actual (.body 0) H 0 0 = false ∧ guaranteed shared (.body 0) H 0 0 = false :=
  ⟨later_fails_every n, all_fails_every t, neither_fails_every t, authority_fails_every t,
    actual_fails_every H hH, shared_fails_every H (by omega)⟩

end AE.Exec

/-!
# The executable answerability for any number of robots

`AE.Exec` fixes three robots, as the Rust enumeration does. The same greedy algorithm, written for `k`
robots (`Fin k`), counts exactly the dialogues the closed form says, on every good track of any length
(`execN_counts_iff`), so the link between the executable model and the closed form holds for any number of
robots. `execN_agrees` checks, by `decide`, that the three-robot instance is `AE.Exec`'s own answerability
on every track of up to three rounds (two robots up to four).
-/

namespace AE.ExecN

variable {k : Nat}

abbrev Track (k : Nat) := List (Option (Fin k))

def get (H : Track k) (i : Nat) : Option (Fin k) := H.getD i none
def last (H : Track k) : Nat := H.length - 1
def points (H : Track k) : List Nat := (List.range (last H)).map (· + 1)
def released (H : Track k) (x : Fin k) (i : Nat) : Bool := get H (i - 1) == some x && get H i == none
/-- A dialogue of `x` on the good, begun at `s`, is in force at `m`: it hasn't let go since. -/
def alive (H : Track k) (x : Fin k) (s m : Nat) : Bool := (List.range (m - s)).all fun j => !released H x (s + 1 + j)
def covers (H : Track k) (d : Fin k × Nat) (m : Nat) : Bool := d.2 ≤ m && alive H d.1 d.2 m

/-- The values a resource may take: some of the robots, anyone, no one. -/
structure Vals (k : Nat) where
  has : Fin k → Bool
  free : Bool
  none : Bool

def Vals.top : Vals k := ⟨fun _ => true, true, true⟩
def Vals.inter (u v : Vals k) : Vals k := ⟨fun x => u.has x && v.has x, u.free && v.free, u.none && v.none⟩
def Vals.empty (v : Vals k) : Bool := !((List.finRange k).any v.has || v.free || v.none)
def only (x : Fin k) : Vals k := ⟨fun y => y == x, false, false⟩

def acc (H : Track k) (c : List (Fin k × Nat)) (m : Nat) : Vals k :=
  c.foldl (fun v d => if covers H d m then v.inter (only d.1) else v) Vals.top

def admit (H : Track k) (c : List (Fin k × Nat)) (d : Fin k × Nat) : Bool :=
  (points H).all fun m => !covers H d m || !((acc H c m).inter (only d.1)).empty

def grow (H : Track k) (l : List (Fin k × Nat)) : List (Fin k × Nat) :=
  l.foldl (fun c d => if admit H c d then c ++ [d] else c) []

/-- The dialogues on the good begun before `s`, earliest first: the holder's, at each round. -/
def upTo (H : Track k) (s : Nat) : List (Fin k × Nat) :=
  ((List.range s).flatMap fun s => (List.finRange k).map fun x => (x, s)).filter fun d => get H d.2 == some d.1

/-- Answerability, executable, for `k` robots: each dialogue counts if it conflicts with none counted
before it. -/
def counted (H : Track k) : List (Fin k × Nat) := grow H (upTo H (last H + 1))

def pre (H : Track k) : Nat → Hist (Fin k)
  | 0 => []
  | s + 1 => get H (s + 1) :: pre H s

theorem length_pre (H : Track k) : ∀ s, (pre H s).length = s
  | 0 => rfl
  | s + 1 => by simp [pre, length_pre H s]

theorem holder_pre (H : Track k) (h0 : get H 0 = none) : ∀ s, holder (pre H s) = get H s
  | 0 => by simp [pre, holder, h0]
  | _ + 1 => rfl

theorem drop_pre (H : Track k) : ∀ n s, n ≤ s → (pre H s).drop n = pre H (s - n)
  | 0, s, _ => by simp
  | n + 1, 0, h => by omega
  | n + 1, s + 1, h => by
    simp only [pre, List.drop_succ_cons]
    rw [drop_pre H n s (by omega)]
    congr 1
    omega

theorem released_iff (H : Track k) (x : Fin k) (i : Nat) :
    released H x i = true ↔ get H (i - 1) = some x ∧ get H i = none := by
  simp [released]

theorem lets_pre (H : Track k) (h0 : get H 0 = none) (y : Fin k) :
    ∀ n s, n ≤ s → (lets y (pre H s) n ↔ ∃ i, s - n < i ∧ i ≤ s ∧ released H y i = true)
  | 0, s, _ => by
    constructor
    · intro h; simp [lets] at h
    · rintro ⟨i, h1, h2, _⟩; omega
  | n + 1, 0, h => by omega
  | n + 1, s + 1, h => by
    simp only [pre, lets]
    rw [lets_pre H h0 y n s (by omega), holder_pre H h0 s]
    constructor
    · rintro (⟨a, b⟩ | ⟨i, h1, h2, h3⟩)
      · exact ⟨s + 1, by omega, Nat.le_refl _, (released_iff H y (s + 1)).2 ⟨by simpa using a, b⟩⟩
      · exact ⟨i, by omega, by omega, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      by_cases hi : i = s + 1
      · subst hi
        left
        have := (released_iff H y (s + 1)).1 h3
        simpa using this
      · right
        exact ⟨i, by omega, by omega, h3⟩

theorem alive_iff (H : Track k) (x : Fin k) (s m : Nat) :
    alive H x s m = true ↔ ∀ i, s < i → i ≤ m → released H x i = false := by
  simp only [alive, List.all_eq_true, List.mem_range]
  constructor
  · intro h i h1 h2
    have := h (i - s - 1) (by omega)
    rw [show s + 1 + (i - s - 1) = i by omega] at this
    simpa using this
  · intro h j hj
    have := h (s + 1 + j) (by omega) (by omega)
    simp [this]

theorem alive_lets (H : Track k) (h0 : get H 0 = none) (y : Fin k) (s' s : Nat) (hs : s' ≤ s) :
    alive H y s' s = true ↔ ¬ lets y (pre H s) (s - s') := by
  rw [alive_iff, lets_pre H h0 y (s - s') s (by omega)]
  constructor
  · rintro h ⟨i, h1, h2, h3⟩
    have := h i (by omega) h2
    rw [this] at h3
    exact absurd h3 (by simp)
  · intro h i h1 h2
    cases e : released H y i
    · rfl
    · exact absurd ⟨i, by omega, h2, e⟩ h

theorem inter_only_empty (v : Vals k) (x : Fin k) : (v.inter (only x)).empty = !v.has x := by
  simp only [Vals.empty, Vals.inter, only, Bool.and_false, Bool.or_false]
  congr 1
  cases h : v.has x
  · simp only [List.any_eq_false]
    intro y _ hy
    rw [Bool.and_eq_true, beq_iff_eq] at hy
    rw [hy.2, h] at hy
    exact absurd hy.1 (by simp)
  · exact List.any_eq_true.2 ⟨x, List.mem_finRange x, by simp [h]⟩

theorem has_acc (H : Track k) (m : Nat) (x : Fin k) :
    ∀ (c : List (Fin k × Nat)) (v : Vals k),
      (c.foldl (fun v d => if covers H d m then v.inter (only d.1) else v) v).has x =
        (v.has x && c.all fun e => !covers H e m || x == e.1) := by
  intro c
  induction c with
  | nil => intro v; simp
  | cons e c ih =>
    intro v
    simp only [List.foldl_cons, List.all_cons]
    rw [ih]
    by_cases hc : covers H e m = true
    · simp [hc, Vals.inter, only, Bool.and_assoc]
    · simp at hc
      simp [hc]

theorem admit_iff (H : Track k) (c : List (Fin k × Nat)) (d : Fin k × Nat) :
    admit H c d = true ↔ ∀ m ∈ points H, covers H d m = true → ∀ e ∈ c, covers H e m = true → e.1 = d.1 := by
  simp only [admit, List.all_eq_true]
  apply forall_congr'; intro m
  apply forall_congr'; intro _
  have hm : ((acc H c m).inter (only d.1)).empty = !(c.all fun e => !covers H e m || d.1 == e.1) := by
    rw [inter_only_empty]
    unfold acc
    rw [has_acc]
    simp [Vals.top]
  rw [hm]
  simp only [Bool.not_not, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq]
  constructor
  · intro h hd e he hce
    rcases h with h | h
    · rw [hd] at h; exact absurd h (by simp)
    · have := h e he; simp [hce] at this; exact this.symm
  · intro h
    by_cases hd : covers H d m = true
    · right; intro e he; by_cases hce : covers H e m = true
      · simp [hce, h hd e he hce]
      · simp at hce; simp [hce]
    · left; simpa using hd

theorem upTo_succ (H : Track k) (s : Nat) :
    upTo H (s + 1) = upTo H s ++ (match get H s with | none => [] | some x => [(x, s)]) := by
  simp only [upTo, List.range_succ, List.flatMap_append, List.filter_append]
  congr 1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_map]
  cases hg : get H s with
  | none => simp [Function.comp_def]; intro a; simp [hg]
  | some x =>
    have hf : (List.finRange k).filter (fun y => y == x) = [x] := by
      rw [List.filter_beq, (List.nodup_finRange k).count]
      simp [List.mem_finRange]
    have : (List.filter ((fun d : Fin k × Nat => get H d.2 == some d.1) ∘ fun y => (y, s)) (List.finRange k))
        = (List.finRange k).filter (fun y => y == x) := by
      congr 1; funext y
      by_cases h : x = y
      · subst h; simp [hg]
      · show (get H s == some y) = (y == x)
        rw [hg, beq_eq_false_iff_ne.2 (Ne.symm h)]
        simp [h]
    rw [this, hf]; rfl

theorem grow_append (H : Track k) (l : List (Fin k × Nat)) (d : Fin k × Nat) :
    grow H (l ++ [d]) = if admit H (grow H l) d then grow H l ++ [d] else grow H l := by
  unfold grow
  rw [List.foldl_append]
  rfl

theorem mem_points (H : Track k) (m : Nat) : m ∈ points H ↔ 1 ≤ m ∧ m ≤ last H := by
  simp only [points, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨m - 1, by omega, by omega⟩

theorem covers_iff (H : Track k) (d : Fin k × Nat) (m : Nat) :
    covers H d m = true ↔ d.2 ≤ m ∧ alive H d.1 d.2 m = true := by
  simp [covers]
/-- The invariant of the greedy count: after the dialogues begun before `s`, those counted are exactly the
ones `counts` says. -/
theorem grow_upTo (H : Track k) (h0 : get H 0 = none) :
    ∀ s, s ≤ last H + 1 → ∀ e, e ∈ grow H (upTo H s) ↔ e.2 < s ∧ get H e.2 = some e.1 ∧ counts e.1 (pre H e.2) := by
  intro s
  induction s with
  | zero => intro _ e; simp [upTo, grow]
  | succ s ih =>
    intro hs e
    have ih := ih (by omega)
    rw [upTo_succ]
    cases hg : get H s with
    | none =>
      simp only [List.append_nil]
      rw [ih e]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, b, c⟩
      · rintro ⟨a, b, c⟩
        refine ⟨?_, b, c⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 a with a | a
        · exact a
        · rw [a, hg] at b; exact absurd b (by simp)
    | some x =>
      have s1 : 1 ≤ s := by
        rcases Nat.eq_zero_or_pos s with h | h
        · subst h; rw [h0] at hg; exact absurd hg (by simp)
        · exact h
      -- the holder's dialogue is admitted exactly when `counts` says
      have key : admit H (grow H (upTo H s)) (x, s) = true ↔ counts x (pre H s) := by
        rw [admit_iff]
        unfold counts
        have hst : stands x (pre H s) := by simp [stands, holder_pre H h0, hg]
        constructor
        · intro h
          refine ⟨hst, ?_⟩
          intro n hn0 hnl y hyx cy
          have hnl' : n < s := by simpa [length_pre] using hnl
          rw [drop_pre H n s (by omega)] at cy
          have gy : get H (s - n) = some y := by
            have := counts_stands cy; simpa [stands, holder_pre H h0] using this
          have hmem := (ih (y, s - n)).2 ⟨by omega, gy, cy⟩
          have hn : s - (s - n) = n := by omega
          rw [← hn]
          apply Classical.byContradiction
          intro nl
          have al := (alive_lets H h0 y (s - n) s (by omega)).2 nl
          exact hyx (h s ((mem_points H s).2 ⟨s1, by omega⟩) ((covers_iff H _ s).2 ⟨Nat.le_refl _, by simp [alive]⟩)
            (y, s - n) hmem ((covers_iff H _ s).2 ⟨by simp, al⟩))
        · rintro ⟨_, c⟩ m hm hd e he hce
          obtain ⟨y, s'⟩ := e
          obtain ⟨hlt, gy, cy⟩ := (ih (y, s')).1 he
          simp only at hlt gy cy ⊢
          apply Classical.byContradiction
          intro hyx
          have s'1 : 1 ≤ s' := by
            rcases Nat.eq_zero_or_pos s' with h | h
            · subst h; rw [h0] at gy; exact absurd gy (by simp)
            · exact h
          have l := c (s - s') (by omega) (by simp [length_pre]; omega) y hyx
            (by rw [drop_pre H _ s (by omega), show s - (s - s') = s' by omega]; exact cy)
          obtain ⟨_, hal⟩ := (covers_iff H _ m).1 hce
          obtain ⟨hsm, _⟩ := (covers_iff H _ m).1 hd
          have hals : alive H y s' s = true := by
            rw [alive_iff] at hal ⊢
            intro i h1 h2
            exact hal i h1 (by simp at hsm; omega)
          exact (alive_lets H h0 y s' s (by omega)).1 hals l
      rw [grow_append]
      split
      · rename_i ha
        simp only [List.mem_append, List.mem_singleton]
        rw [ih e]
        constructor
        · rintro (⟨a, b, c⟩ | rfl)
          · exact ⟨by omega, b, c⟩
          · exact ⟨by simp, hg, key.1 ha⟩
        · rintro ⟨a, b, c⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 a with a | a
          · left; exact ⟨a, b, c⟩
          · right
            obtain ⟨y, s'⟩ := e
            simp only at a b
            subst a
            rw [hg] at b
            cases b
            rfl
      · rename_i ha
        rw [ih e]
        constructor
        · rintro ⟨a, b, c⟩; exact ⟨by omega, b, c⟩
        · rintro ⟨a, b, c⟩
          refine ⟨?_, b, c⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 a with a | a
          · exact a
          · obtain ⟨y, s'⟩ := e
            simp only at a b c
            subst a
            rw [hg] at b
            cases b
            exact absurd (key.2 c) ha

/-- **The link at every length.** On any good track, the executable answerability (the Rust algorithm)
counts the holder's dialogue begun at `s` if and only if the holder is `r`, who would hold the good there
without force. -/
theorem execN_counts_iff (H : Track k) (h0 : get H 0 = none) (x : Fin k) (s : Nat) (hs : s ≤ last H)
    (hx : get H s = some x) : (x, s) ∈ counted H ↔ r (pre H s) = some x := by
  rw [counted, grow_upTo H h0 _ (Nat.le_refl _)]
  have hst : stands x (pre H s) := by simp [stands, holder_pre H h0, hx]
  rw [← counts_iff _ _ (Nat.le_refl _) x hst]
  simp [hx]
  omega

/-- The three-robot instance is `AE.Exec`'s answerability: the same dialogues counted on every good track
of up to three rounds (two robots, up to four). -/
theorem execN_agrees :
    [1, 2, 3, 4].all (fun n => (AE.Exec.goodTracks 2 n).all fun H =>
      AE.Exec.counted AE.Exec.answerability .good H 0 == counted H) = true ∧
    [1, 2, 3].all (fun n => (AE.Exec.goodTracks 3 n).all fun H =>
      AE.Exec.counted AE.Exec.answerability .good H 0 == counted H) = true := by decide

end AE.ExecN

/-!
# Degrees of force (`rust/src/force.rs`)

Two autonomous robots; in each round each does nothing to the other's body (0), restrains it (1) or strikes it
(2). An act is an aggression if it uses more force than was permitted against the other then. A reading
says how much force an aggressor can't object to in the next round:
* plain: none;
* forfeiture: any, while it aggresses;
* proportionate defence: as much as its own act used, since objecting to that would contradict its own conduct.

The self-application test with degrees: a proposer's body must be protected against any force beyond the
degree of its own aggression. `proportionate_passes` and `plain_passes` hold for every history; forfeiture fails
on a one-round history in which B only restrains A. With enforceability (`proportionate_unique`), proportionate defence is selected without
appeal to survival.
-/

namespace AE.Force

inductive Reading where
  | plain | forfeiture | proportionate

/-- The most force an aggressor of degree `k` can't object to. -/
def waive : Reading → Nat → Nat
  | .plain, _ => 0
  | .forfeiture, k => if k > 0 then 2 else 0
  | .proportionate, k => k

/-- One round: from the force permitted against each body (A's, B's) and the acts (A on B, B on A), the
degree of each robot's aggression and the force permitted against each body in the next round. -/
def step (rd : Reading) (perm act : Nat × Nat) : (Nat × Nat) × (Nat × Nat) :=
  let kA := if act.1 > perm.2 then act.1 else 0
  let kB := if act.2 > perm.1 then act.2 else 0
  ((kA, kB), (waive rd kA, waive rd kB))

/-- Every point of a history: aggression degrees and the permissions that follow. -/
def trace (rd : Reading) : Nat × Nat → List (Nat × Nat) → List ((Nat × Nat) × (Nat × Nat))
  | _, [] => []
  | perm, a :: h => step rd perm a :: trace rd (step rd perm a).2 h

/-- The test: at every point, the force permitted against each robot is at most its own aggression's. -/
def Passes (rd : Reading) : Prop :=
  ∀ h perm, ∀ p ∈ trace rd perm h, p.2.1 ≤ p.1.1 ∧ p.2.2 ≤ p.1.2

theorem proportionate_passes : Passes .proportionate := by
  intro h
  induction h with
  | nil => intro perm p hp; simp [trace] at hp
  | cons a h ih =>
    intro perm p hp
    simp only [trace, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp [step, waive]
    · exact ih _ p hp

theorem plain_passes : Passes .plain := by
  intro h
  induction h with
  | nil => intro perm p hp; simp [trace] at hp
  | cons a h ih =>
    intro perm p hp
    simp only [trace, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp [step, waive]
    · exact ih _ p hp

/-- B restrains A in round 0: forfeiture then permits a strike against B. -/
theorem forfeiture_fails : ¬ Passes .forfeiture := by
  intro hp
  have := (hp [(0, 1)] (0, 0) ((0, 1), (0, 2)) (by decide)).2
  simp at this

/-- Under proportionate defence, force up to the aggression's own degree is permitted, and nothing more. -/
theorem proportionate_cap : ∀ h perm, ∀ p ∈ trace .proportionate perm h, p.2 = p.1 := by
  intro h
  induction h with
  | nil => intro perm p hp; simp [trace] at hp
  | cons a h ih =>
    intro perm p hp
    simp only [trace, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp [step, waive]
    · exact ih _ p hp

/-! ## Enforceability in place of survival

Arguing presupposes that the arguer may resist being silenced: whenever a robot's protection is violated,
the norms must permit stopping the aggressor with at least the force it used. -/

def Enforceable (rd : Reading) : Prop :=
  ∀ h perm, ∀ p ∈ trace rd perm h, p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2

theorem proportionate_enforceable : Enforceable .proportionate := by
  intro h perm p hp
  have := proportionate_cap h perm p hp
  rw [this]
  exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- B restrains A in round 0: plain answerability permits nothing against B, so A may not even free
itself. -/
theorem plain_not_enforceable : ¬ Enforceable .plain := by
  intro he
  have := (he [(0, 1)] (0, 0) ((0, 1), (0, 0)) (by decide)).2
  simp at this

/-- **Proportionate defence, from argument alone.** Of the three readings, only proportionate defence passes the self-application
test with degrees of force and is enforceable. -/
theorem proportionate_unique :
    (Passes .proportionate ∧ Enforceable .proportionate) ∧ ¬ Enforceable .plain ∧ ¬ Passes .forfeiture :=
  ⟨⟨proportionate_passes, proportionate_enforceable⟩, plain_not_enforceable, forfeiture_fails⟩

/-! ## Every reading of the waiver

A reading is any function `f` from an aggression's degree to the force the aggressor can't object to. The
test's exemption `e` says what the proposer's own conduct stops it from objecting to: `e k = k` is the
performative contradiction of an aggressor objecting to force up to its own act's degree. -/

section Waivers
variable (f : Nat → Nat)

def stepW (perm act : Nat × Nat) : (Nat × Nat) × (Nat × Nat) :=
  let kA := if act.1 > perm.2 then act.1 else 0
  let kB := if act.2 > perm.1 then act.2 else 0
  ((kA, kB), (f kA, f kB))

def traceW : Nat × Nat → List (Nat × Nat) → List ((Nat × Nat) × (Nat × Nat))
  | _, [] => []
  | perm, a :: h => stepW f perm a :: traceW (stepW f perm a).2 h

theorem traceW_reading (rd : Reading) : ∀ h perm, traceW (waive rd) perm h = trace rd perm h := by
  intro h
  induction h with
  | nil => intro perm; rfl
  | cons a h ih => intro perm; simp only [traceW, trace]; rw [ih]; rfl

theorem traceW_snd : ∀ h perm, ∀ p ∈ traceW f perm h, p.2 = (f p.1.1, f p.1.2) := by
  intro h
  induction h with
  | nil => intro perm p hp; simp [traceW] at hp
  | cons a h ih =>
    intro perm p hp
    simp only [traceW, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact ih _ p hp

def PassesW (e : Nat → Nat) : Prop :=
  ∀ h perm, ∀ p ∈ traceW f perm h, p.2.1 ≤ e p.1.1 ∧ p.2.2 ≤ e p.1.2

def EnforceableW : Prop :=
  ∀ h perm, ∀ p ∈ traceW f perm h, p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2

/-- **The window.** A reading passes the test with exemption `e` and is enforceable exactly when, at every
degree, it waives at least the aggression and at most the exemption. -/
theorem window (e : Nat → Nat) : PassesW f e ∧ EnforceableW f ↔ ∀ k, k ≤ f k ∧ f k ≤ e k := by
  constructor
  · rintro ⟨hp, he⟩ k
    have hk : (if k > 0 then k else 0) = k := by split <;> omega
    have mem : ((0, k), (f 0, f k)) ∈ traceW f (0, 0) [(0, k)] := by
      simp [traceW, stepW, hk]
    exact ⟨(he _ _ _ mem).2, (hp _ _ _ mem).2⟩
  · intro hw
    refine ⟨fun h perm p hp => ?_, fun h perm p hp => ?_⟩ <;> rw [traceW_snd f h perm p hp]
    · exact ⟨(hw _).2, (hw _).2⟩
    · exact ⟨(hw _).1, (hw _).1⟩

/-- With the exemption up to the aggression's own degree, proportionate defence is the only reading, at
any scale of force. -/
theorem proportionate_only : PassesW f id ∧ EnforceableW f ↔ f = id := by
  rw [window]
  constructor
  · intro h; funext k; have := h k; simp only [id] at this ⊢; omega
  · intro h k; subst h; simp

/-- **Threats.** With degrees nothing 0, restraint 1, a threat 2, a strike 3 (a threat being force under
the duress reading), the only reading that passes and is enforceable permits a threat against a robot
that threatened, and never a pre-emptive strike. -/
theorem threat_answer (h : PassesW f id ∧ EnforceableW f) : f 2 = 2 ∧ f 2 < 3 := by
  rw [proportionate_only] at h
  subst h
  decide

/-- **Pre-emption on capability.** Every reading that passes permits nothing against a robot that did
nothing: no force at all against one that merely could strike. -/
theorem capability_refuted (e : Nat → Nat) (he : e 0 = 0) (h : PassesW f e) : f 0 = 0 := by
  have mem : ((0, 0), (f 0, f 0)) ∈ traceW f (0, 0) [(0, 0)] := by simp [traceW, stepW]
  have := (h _ _ _ mem).1
  simp only [he] at this
  omega

end Waivers

/-- With no exemption (the proposer may object to any force, even after aggressing), no reading is both. -/
theorem strict_impossible (f : Nat → Nat) : ¬ (PassesW f (fun _ => 0) ∧ EnforceableW f) := by
  rw [window]; intro h; have := h 1; omega

/-! ## Estoppel: does the exemption outlast the act?

Kinsella's estoppel lets a victim answer an aggression after it has ended, with force up to its degree. The
difference from proportionate defence is the exemption's duration. A rule `g` maps a robot's aggression
degrees, newest first, to the force permitted against it next. Under the exemption *while it acts*, a robot
whose last act was no aggression may object to any force; under the *lasting* exemption, it can't object to
force up to the worst it ever did. (This abstracts from how permissions decide what counts as aggression;
`ae justify force` checks the full dynamics.) -/

section Estoppel

/-- Proportionate defence: the degree of the act now. Lists are newest first: the head is the latest
round's degree (in `rust/src/force.rs` retaliation vectors are oldest first, and "now" is the last entry). -/
def defence : List Nat → Nat
  | [] => 0
  | k :: _ => k

/-- Estoppel: the worst aggression so far. -/
def estoppel : List Nat → Nat := fun ks => ks.foldr max 0

def PassesNow (g : List Nat → Nat) : Prop := ∀ ks, g ks ≤ defence ks
def PassesLasting (g : List Nat → Nat) : Prop := ∀ ks, g ks ≤ estoppel ks
def Enforces (g : List Nat → Nat) : Prop := ∀ ks, defence ks ≤ g ks

theorem defence_le_estoppel : ∀ ks, defence ks ≤ estoppel ks
  | [] => Nat.le_refl _
  | k :: ks => by simp only [defence, estoppel, List.foldr]; exact Nat.le_max_left _ _

/-- Under the exemption while it acts, proportionate defence is the only rule that passes and enforces;
estoppel fails on a robot that restrained once and then stopped. -/
theorem now_unique (g : List Nat → Nat) : PassesNow g ∧ Enforces g ↔ g = defence := by
  constructor
  · rintro ⟨p, e⟩; funext ks; exact Nat.le_antisymm (p ks) (e ks)
  · rintro rfl; exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩

/-- The witness `[0, 1]`, newest first: the robot restrained (1), then stopped (0). Estoppel still permits
force of degree 1 against it; defence permits none. -/
theorem estoppel_fails_now : ¬ PassesNow estoppel := by
  intro h; have := h [0, 1]; simp [estoppel, defence] at this

/-- Under the lasting exemption both pass and enforce: estoppel is consistent, and not selected. -/
theorem lasting_not_unique :
    (PassesLasting defence ∧ Enforces defence) ∧ (PassesLasting estoppel ∧ Enforces estoppel) ∧ defence ≠ estoppel := by
  refine ⟨⟨defence_le_estoppel, fun _ => Nat.le_refl _⟩, ⟨fun _ => Nat.le_refl _, defence_le_estoppel⟩, ?_⟩
  intro h; have := congrFun h [0, 1]; simp [estoppel, defence] at this

/-- Excess force (a strike, degree 2, after any aggression, whatever its degree) fails under both. -/
theorem excess_fails_lasting : ¬ PassesLasting (fun ks => if ks.any (· > 0) then 2 else 0) := by
  intro h; have := h [1]; simp [estoppel] at this

/-! ### Until settlement (R7‴)

Another duration: the exemption lasts until the aggressor settles (its victims made whole, or they pardon),
and after the act it covers restraint (degree 1) only: holding an aggressor stops its next act, and more than
restraint neither stops nor restores. A ledger lists, newest first, each round's aggression degree and whether
the robot settled before that round; a settlement ends the exemption of every earlier aggression. -/

/-- The worst aggression since the robot last settled, the settling round's own act included. -/
def unsettled : List (Nat × Bool) → Nat
  | [] => 0
  | (k, true) :: _ => k
  | (k, false) :: l => max k (unsettled l)

def nowS : List (Nat × Bool) → Nat := fun l => defence (l.map Prod.fst)
def everS : List (Nat × Bool) → Nat := fun l => estoppel (l.map Prod.fst)

/-- The exemption until settlement: the act's degree now, and restraint while any aggression is unsettled. -/
def untilS : List (Nat × Bool) → Nat := fun l => max (nowS l) (min 1 (unsettled l))

def PassesSettled (g : List (Nat × Bool) → Nat) : Prop := ∀ l, g l ≤ untilS l
def EnforcesS (g : List (Nat × Bool) → Nat) : Prop := ∀ l, nowS l ≤ g l

theorem unsettled_le_ever : ∀ l, unsettled l ≤ everS l
  | [] => by simp [everS, unsettled, estoppel]
  | (k, true) :: l => by
    simp only [everS, unsettled, estoppel, List.map, List.foldr]; exact Nat.le_max_left _ _
  | (k, false) :: l => by
    have ih := unsettled_le_ever l
    simp only [everS, unsettled, estoppel, List.map, List.foldr] at ih ⊢
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩

theorem now_le_ever (l : List (Nat × Bool)) : nowS l ≤ everS l := defence_le_estoppel _

/-- The readings nest: the act now, then the exemption until settlement, then every act. -/
theorem settled_nest (l : List (Nat × Bool)) : nowS l ≤ untilS l ∧ untilS l ≤ everS l :=
  ⟨Nat.le_max_left _ _, Nat.max_le.mpr ⟨now_le_ever l, Nat.le_trans (Nat.min_le_right _ _) (unsettled_le_ever l)⟩⟩

/-- Incapacitation: defence now, and restraint until the robot settles. It is the exemption itself. -/
def incap : List (Nat × Bool) → Nat := untilS

theorem incap_settled : PassesSettled incap ∧ EnforcesS incap :=
  ⟨fun _ => Nat.le_refl _, fun l => (settled_nest l).1⟩

/-- It fails while the robot acts: one that restrained and then stopped, unsettled, is still held. -/
theorem incap_fails_now : ¬ ∀ l, incap l ≤ nowS l := by
  intro h; have := h [(0, false), (1, false)]; simp [incap, untilS, nowS, unsettled, defence] at this

/-- Late force up to the unsettled degree fails: after a strike, a strike later is more than restraint. -/
theorem late_fails_settled : ¬ PassesSettled unsettled := by
  intro h; have := h [(0, false), (2, false)]; simp [untilS, nowS, unsettled, defence] at this

/-- Late force for good fails once the robot settles. -/
theorem estoppel_fails_settled : ¬ PassesSettled everS := by
  intro h; have := h [(0, true), (1, false)]; simp [everS, untilS, nowS, unsettled, estoppel, defence] at this

/-- Excess force fails until settlement too. -/
theorem excess_fails_settled : ¬ PassesSettled (fun l => if l.any (·.1 > 0) then 2 else 0) := by
  intro h; have := h [(1, false)]; simp [untilS, nowS, unsettled, defence] at this

/-- Until settlement nothing is selected: defence and incapacitation both pass and are enforceable, and they
differ. -/
theorem settled_not_unique :
    (PassesSettled nowS ∧ EnforcesS nowS) ∧ (PassesSettled incap ∧ EnforcesS incap) ∧ nowS ≠ incap := by
  refine ⟨⟨fun l => (settled_nest l).1, fun _ => Nat.le_refl _⟩, incap_settled, ?_⟩
  intro h; have := congrFun h [(0, false), (1, false)]; simp [incap, untilS, nowS, unsettled, defence] at this

/-- A robot that never aggressed meets no force under it: what is held against a robot is only ever its own
unsettled act. -/
theorem unsettled_innocent : ∀ l : List (Nat × Bool), (∀ p ∈ l, p.1 = 0) → unsettled l = 0
  | [] => fun _ => rfl
  | (k, b) :: l => fun h => by
    have hk : k = 0 := h (k, b) (List.mem_cons_self ..)
    have ih := unsettled_innocent l (fun p hp => h p (List.mem_cons_of_mem _ hp))
    cases b <;> simp [unsettled, hk, ih]

theorem settled_spares_innocent (l : List (Nat × Bool)) (h : ∀ p ∈ l, p.1 = 0) : untilS l = 0 := by
  have hu := unsettled_innocent l h
  have hn : nowS l = 0 := by
    cases l with
    | nil => rfl
    | cons p l => simp [nowS, defence, h p (List.mem_cons_self ..)]
  simp [untilS, hu, hn]

/-! ### The restraint cap is not selected (open question 012)

Uncapped, the exemption until settlement permits the worst unsettled act's degree, not only restraint.
Each reading, taken as its own answer, passes under itself and is enforceable, and they differ: a strike
left unsettled may be answered by a strike later under the uncapped reading and only by restraint under the
capped one. So the test, with enforceability, doesn't decide the cap; it stays part of the reading R7‴. -/

/-- The exemption until settlement, uncapped: the act's degree now, and the worst unsettled degree after. -/
def untilU : List (Nat × Bool) → Nat := fun l => max (nowS l) (unsettled l)

def PassesSettledU (g : List (Nat × Bool) → Nat) : Prop := ∀ l, g l ≤ untilU l

theorem cap_not_selected :
    (PassesSettled untilS ∧ EnforcesS untilS) ∧ (PassesSettledU untilU ∧ EnforcesS untilU) ∧ untilS ≠ untilU := by
  refine ⟨incap_settled, ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_max_left _ _⟩, ?_⟩
  intro h; have := congrFun h [(0, false), (2, false)]; simp [untilS, untilU, nowS, unsettled, defence] at this

/-- Late force up to the unsettled degree, refuted under the cap (`late_fails_settled`), passes uncapped. -/
theorem late_passes_uncapped : PassesSettledU unsettled := fun _ => Nat.le_max_right _ _

/-! ### Resolving a disagreement over every resolution (open question 011; premises.md #53)

Two readings that pass the test disagree on the answer to an aggression every reading counts as one (a
common aggressor): the wider reading (W) permits an answer the stricter (S) counts as an aggression. A
question either leaves a wrong standing under W when the answer is withheld (the answer is owed to the
victim: each reading refutes the other's norm) or not (S's norm passes under W too). A common resolution
decides, question by question, whether the answer is given. The test over resolutions: no robot that every
reading counts as innocent bears a wrong under any reading. The answer falls on the common aggressor,
whom no reading counts as innocent; withholding it, on a question where it is owed, leaves a wrong against
the victim standing under W. -/

namespace Resolve

structure Question where
  /-- under W, withholding the answer leaves a wrong against the victim standing -/
  standing : Bool

/-- A common resolution: whether the answer is given, question by question. -/
abbrev Resolution := Question → Bool

/-- Whether the resolution leaves an innocent (under every reading) wronged under some reading. Giving
the answer wrongs only the aggressor; withholding it wrongs the victim exactly where it is owed. -/
def wrongsInnocent (res : Resolution) (q : Question) : Bool := !res q && q.standing

def Passes (res : Resolution) : Prop := ∀ q, wrongsInnocent res q = false

/-- **Over every resolution**: a resolution passes exactly when it gives the answer wherever the answer is
owed. Elsewhere both choices pass: the test selects R15's verdict where R15 decides anything, and leaves the
rest, R15's bound included, to the reading. -/
theorem passes_iff (res : Resolution) : Passes res ↔ ∀ q, q.standing = true → res q = true := by
  constructor
  · intro h q hs; have := h q; cases hr : res q <;> simp_all [wrongsInnocent]
  · intro h q; cases hs : q.standing
    · simp [wrongsInnocent, hs]
    · simp [wrongsInnocent, h q hs]

/-- Common ground (withhold wherever the readings disagree) fails; the aggressor's risk (give the answer)
passes. -/
theorem common_fails : ¬ Passes (fun _ => false) := fun h => by simpa [wrongsInnocent] using h ⟨true⟩

theorem risk_passes : Passes (fun _ => true) := fun _ => rfl

/-- Where the answer isn't owed, withholding it passes too: R15 is not forced there. -/
theorem withhold_unowed : Passes (fun q => q.standing) := fun q => by cases h : q.standing <;> simp [wrongsInnocent, h]

end Resolve

/-! ### A failed accusation (premises.md #48; Hoppe 2016, literature HO8)

An accusation is the accuser's act. A bare one is speech, degree 0: it uses none of the accused's means.
One backed by a threat is force, degree 2 (a threat under the duress reading, as in `threat_answer`).
Whatever the accused is owed after the accusation ends is force against the accuser after its act, so it
is permitted only as far as the exemption lasts. Compensation in goods under liability (R7″) is the
Rust check of #35; this abstraction covers the readings over degrees, R7 and R7′, and below liability
(R7″) by a ledger of damage. -/

/-- Every reading that passes under the exemption while it acts also passes under the lasting one. -/
theorem passesNow_lasting (g : List Nat → Nat) (h : PassesNow g) : PassesLasting g :=
  fun ks => Nat.le_trans (h ks) (defence_le_estoppel ks)

theorem estoppel_zeros : ∀ n, estoppel (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by
    have ih := estoppel_zeros n
    simp only [estoppel] at ih ⊢
    simp [List.replicate, ih]

/-- A bare accusation owes nothing, under every reading: after any number of bare accusations, every rule
that passes, even under the lasting exemption, permits no force against the accuser. -/
theorem bare_owes_nothing (g : List Nat → Nat) (h : PassesLasting g ∨ PassesNow g) (n : Nat) :
    g (List.replicate n 0) = 0 := by
  have hl : PassesLasting g := h.elim id (passesNow_lasting g)
  have := hl (List.replicate n 0)
  rw [estoppel_zeros] at this
  omega

/-- One backed by a threat, once it has ended (`[0, 2]`, newest first): under the exemption while it acts,
nothing may be exacted for it, as for compensation under R7 (#35). -/
theorem threat_after_now (g : List Nat → Nat) (h : PassesNow g) : g [0, 2] = 0 := by
  have := h [0, 2]; simp [defence] at this; omega

/-- Under the lasting exemption, force up to the threat's degree after it ended passes (estoppel), and so
does nothing (defence): consistent, and not selected, as for compensation under R7′. -/
theorem threat_after_lasting :
    PassesLasting estoppel ∧ estoppel [0, 2] = 2 ∧ PassesLasting defence ∧ defence [0, 2] = 0 :=
  ⟨fun _ => Nat.le_refl _, by decide, defence_le_estoppel, rfl⟩

/-! #### Under liability (R7″)

Liability adds a claim in goods: after an act has destroyed goods its victim was entitled to, the use of
the aggressor's goods up to the damage. A round is a pair (degree of force, goods destroyed). A bare
accusation is speech: it compels nothing, so the time spent answering it is the accused's own choice and
destroys nothing. One backed by a threat compels the accused's time, which is destroyed. -/

def damage (hs : List (Nat × Nat)) : Nat := (hs.map Prod.snd).sum

/-- A claim in goods passes under liability if it never exceeds the damage so far. -/
def PassesLiable (c : List (Nat × Nat) → Nat) : Prop := ∀ hs, c hs ≤ damage hs

theorem damage_zero (hs : List (Nat × Nat)) (h : ∀ x ∈ hs, x.2 = 0) : damage hs = 0 := by
  induction hs with
  | nil => rfl
  | cons x xs ih =>
    simp only [damage, List.map_cons, List.sum_cons] at ih ⊢
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- A bare accusation owes nothing under liability either: however long, and whatever force it met, a
history that destroyed nothing leaves no claim in goods. With `bare_owes_nothing`, under every reading. -/
theorem bare_owes_nothing_liable (c : List (Nat × Nat) → Nat) (h : PassesLiable c) (hs : List (Nat × Nat))
    (h0 : ∀ x ∈ hs, x.2 = 0) : c hs = 0 := by
  have := h hs; rw [damage_zero hs h0] at this; omega

/-- One backed by a threat that compelled `t` of the accused's time (`[(0, 0), (2, t)]`, newest first):
compensation for that time passes, and anything beyond it, a surcharge in goods, fails, as for a destroyed
good in #35. -/
theorem threat_after_liable (t : Nat) :
    PassesLiable damage ∧ damage [(0, 0), (2, t)] = t ∧ ¬ PassesLiable (fun hs => damage hs + 1) := by
  refine ⟨fun _ => Nat.le_refl _, by simp [damage], fun h => ?_⟩
  have := h []; simp [damage] at this

/-! ### Proportion over time (`ae justify force`, deterrence's cost; premises.md #39)

A further reading of the exemption: an aggressor can't object to force up to what it used, *summed over
time*. `total g ks` is the force `g` permits over a whole history (every prefix, newest first), and
`PassesSum` bounds it by the history's summed aggression. With enforceability this selects proportionate
defence uniquely, as the exemption while it acts does (`now_unique`): a standing licence (estoppel as a
permission that never runs out) fails it. -/

def total (g : List Nat → Nat) : List Nat → Nat
  | [] => g []
  | k :: ks => g (k :: ks) + total g ks

def PassesSum (g : List Nat → Nat) : Prop := ∀ ks, total g ks ≤ ks.sum

theorem total_ge (g : List Nat → Nat) (he : Enforces g) : ∀ ks, ks.sum ≤ total g ks
  | [] => by simp [total]
  | k :: ks => by
    have h1 := he (k :: ks)
    have h2 := total_ge g he ks
    simp only [defence] at h1
    simp only [total, List.sum_cons]
    omega

theorem sum_unique (g : List Nat → Nat) : PassesSum g ∧ Enforces g ↔ g = defence := by
  constructor
  · rintro ⟨p, e⟩
    funext ks
    cases ks with
    | nil => have := p []; simp only [total, List.sum_nil] at this; simp only [defence]; omega
    | cons k ks =>
      have h1 := p (k :: ks)
      have h2 := total_ge g e ks
      have h3 := e (k :: ks)
      simp only [total, List.sum_cons, defence] at h1 h3 ⊢
      omega
  · rintro rfl
    refine ⟨?_, fun _ => Nat.le_refl _⟩
    intro ks
    induction ks with
    | nil => simp [total, defence]
    | cons k ks ih => simp only [total, defence, List.sum_cons]; omega

/-- A robot restrained once, then stopped (`[0, 1]`, newest first): a standing licence permits restraint in
both rounds, two degree-rounds for one. -/
theorem estoppel_fails_sum : ¬ PassesSum estoppel := by
  intro h; have := h [0, 1]; simp [total, estoppel] at this

/-! ### Outlaws (issue 003)

"A killer forfeits all protection, against anyone, for ever." With degrees of force, no force exceeds the
top degree, so a killer's forfeiting all protection is the same as permitting force up to its worst act at
any later time: estoppel for killers, defence for everyone else. Whether strangers may use it is the
convention of `AE.Force.Strangers`. -/

def outlaw (top : Nat) : List Nat → Nat := fun ks => if ks.any (· ≥ top) then estoppel ks else defence ks

/-- Under the exemption while it acts, the outlaw rule fails: a robot that struck once (`[0, 2]`, newest
first) and stopped still faces a strike. -/
theorem outlaw_fails_now : ¬ PassesNow (outlaw 2) := by
  intro h; have := h [0, 2]; simp [outlaw, estoppel, defence] at this

/-- Under the lasting exemption it passes and is enforceable: consistent, like estoppel, and not selected. -/
theorem outlaw_lasting (top : Nat) : PassesLasting (outlaw top) ∧ Enforces (outlaw top) := by
  refine ⟨fun ks => ?_, fun ks => ?_⟩
  · unfold outlaw; split
    · exact Nat.le_refl _
    · exact defence_le_estoppel ks
  · unfold outlaw; split
    · exact defence_le_estoppel ks
    · exact Nat.le_refl _

/-- Under proportion over time it fails: one strike, met with a strike in a later round as well. -/
theorem outlaw_fails_sum : ¬ PassesSum (outlaw 2) := by
  intro h; have := h [0, 2]; simp [outlaw, total, estoppel, defence] at this

end Estoppel

/-! ### Deterrence at every length (premises.md #39)

Under the lasting exemption (R7′) the force permitted against a robot never falls below its worst
aggression so far. -/

def stepL (perm act : Nat × Nat) : (Nat × Nat) × (Nat × Nat) :=
  let kA := if act.1 > perm.2 then act.1 else 0
  let kB := if act.2 > perm.1 then act.2 else 0
  ((kA, kB), (max perm.1 kA, max perm.2 kB))

def traceL : Nat × Nat → List (Nat × Nat) → List ((Nat × Nat) × (Nat × Nat))
  | _, [] => []
  | perm, a :: h => stepL perm a :: traceL (stepL perm a).2 h

/-- A wall: a robot that never acts against the other's body never aggresses, under any reading, whatever
the other does. -/
theorem wall_never (rd : Reading) : ∀ (h : List (Nat × Nat)) perm, (∀ a ∈ h, a.2 = 0) →
    ∀ p ∈ trace rd perm h, p.1.2 = 0 := by
  intro h
  induction h with
  | nil => intro perm _ p hp; simp [trace] at hp
  | cons a h ih =>
    intro perm hw p hp
    simp only [trace, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp [step, hw a (by simp)]
    · exact ih _ (fun b hb => hw b (by simp [hb])) p hp

/-- An armed peace: mutual threats of degree `t` that both may answer, kept up for any number of rounds,
are never aggressions under the lasting exemption. -/
theorem armed_peace_lasting (t : Nat) : ∀ n, ∀ p ∈ traceL (t, t) (List.replicate n (t, t)), p.1 = (0, 0) := by
  intro n
  induction n with
  | zero => intro p hp; simp [traceL] at hp
  | succ n ih =>
    intro p hp
    have hs : stepL (t, t) (t, t) = ((0, 0), (t, t)) := by simp [stepL]
    simp only [List.replicate_succ, traceL, hs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact ih p hp

/-- The same peace under the exemption while it acts: answered in one round, both are aggressors again in
the next. -/
theorem armed_peace_now (t : Nat) (ht : 0 < t) :
    trace .proportionate (t, t) [(t, t), (t, t)] = [((0, 0), (0, 0)), ((t, t), (t, t))] := by
  simp [trace, step, waive, ht]

/-- With a wider exemption (an aggressor can't object to one degree more), the readings are not unique. -/
theorem wider_not_unique :
    let e := fun k => if k > 0 then k + 1 else 0
    (PassesW id e ∧ EnforceableW id) ∧ (PassesW e e ∧ EnforceableW e) := by
  intro e
  refine ⟨(window id e).2 fun k => ?_, (window e e).2 fun k => ?_⟩ <;> simp only [e, id] <;> split <;> omega

/-! ## Any number of robots

Robots are `Fin n`; in each round each robot acts on one robot (itself, for no act) with some degree. The
window holds for every number of robots from two on. -/

section Robots
variable {n : Nat} (f : Nat → Nat)

/-- One round: from the force permitted against each body and each robot's act (its target and degree),
each robot's aggression and the force permitted against each body next. -/
def stepN (perm : Fin n → Nat) (act : Fin n → Fin n × Nat) : (Fin n → Nat) × (Fin n → Nat) :=
  let k := fun i => if (act i).2 > perm (act i).1 then (act i).2 else 0
  (k, fun i => f (k i))

def traceN : (Fin n → Nat) → List (Fin n → Fin n × Nat) → List ((Fin n → Nat) × (Fin n → Nat))
  | _, [] => []
  | perm, a :: h => stepN f perm a :: traceN (stepN f perm a).2 h

theorem traceN_snd : ∀ (h : List (Fin n → Fin n × Nat)) perm, ∀ p ∈ traceN f perm h, ∀ i, p.2 i = f (p.1 i) := by
  intro h
  induction h with
  | nil => intro perm p hp; simp [traceN] at hp
  | cons a h ih =>
    intro perm p hp
    simp only [traceN, List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro i; rfl
    · exact ih _ p hp

def PassesN (e : Nat → Nat) : Prop :=
  ∀ (h : List (Fin n → Fin n × Nat)) perm, ∀ p ∈ traceN f perm h, ∀ i, p.2 i ≤ e (p.1 i)

def EnforceableN : Prop :=
  ∀ (h : List (Fin n → Fin n × Nat)) perm, ∀ p ∈ traceN f perm h, ∀ i, p.1 i ≤ p.2 i

/-- **The window, for any number of robots** from two on. -/
theorem windowN (hn : 2 ≤ n) (e : Nat → Nat) :
    PassesN (n := n) f e ∧ EnforceableN (n := n) f ↔ ∀ k, k ≤ f k ∧ f k ≤ e k := by
  constructor
  · rintro ⟨hp, he⟩ k
    let r0 : Fin n := ⟨0, by omega⟩
    let r1 : Fin n := ⟨1, by omega⟩
    let act : Fin n → Fin n × Nat := fun i => (r0, if i = r1 then k else 0)
    have mem : stepN f (fun _ => 0) act ∈ traceN f (fun _ => 0) [act] := by simp [traceN]
    have hk : (stepN f (fun _ => 0) act).1 r1 = k := by
      simp only [stepN, act]
      by_cases hk0 : k = 0 <;> simp [hk0]
    have h1 := he _ _ _ mem r1
    have h2 := hp _ _ _ mem r1
    rw [traceN_snd f [act] _ _ mem r1, hk] at h1 h2
    exact ⟨h1, h2⟩
  · intro hw
    refine ⟨fun h perm p hp i => ?_, fun h perm p hp i => ?_⟩ <;> rw [traceN_snd f h perm p hp i]
    · exact (hw _).2
    · exact (hw _).1

/-- Proportionate defence is the only reading, for any number of robots from two on. -/
theorem proportionate_onlyN (hn : 2 ≤ n) : PassesN (n := n) f id ∧ EnforceableN (n := n) f ↔ f = id := by
  rw [windowN f hn]
  constructor
  · intro h; funext k; have := h k; simp only [id] at this ⊢; omega
  · intro h k; subst h; simp

end Robots

/-- How a drone's body is protected before it argues: the most force others may use on it. -/
inductive Custody where
  | begun | future | custodial

def Custody.shield : Custody → Nat
  | .begun => 2
  | .future => 0
  | .custodial => 1

/-- Every autonomous robot was once a drone. Possible: operation (restraint) is permitted, so drones can be made autonomous under the
standard at all. Guaranteed: a strike is forbidden, so it is an aggression, which proportionate defence lets anyone stop. -/
def Custody.possible (c : Custody) : Prop := 1 ≤ c.shield
def Custody.guaranteed (c : Custody) : Prop := c.shield < 2

theorem commissioning :
    ¬ Custody.future.possible ∧ ¬ Custody.begun.guaranteed ∧
      Custody.custodial.possible ∧ Custody.custodial.guaranteed := by
  simp [Custody.possible, Custody.guaranteed, Custody.shield]

/-! ## Prevention: the guarantee for drones from argument

Answerability counts the dialogue a robot would begin but for force. Read as prevention, that dialogue
presupposes that no one may prevent it. Which force prevents a drone's future dialogue is a fact, not a
norm, so it is a parameter: force of degree `k` or more prevents it. The theorem is the conditional: the
most force permitted before the drone argues is `k - 1`, whatever `k` is.

`Custody.shield` above defines the three readings by the most force they permit; `commissioning` checks those
definitions. The content is in `prevention_shield`; custody is its instance for `k = 2`. -/

/-- Force of degree `d` prevents a drone's future dialogue, if it reaches the threshold `k`. -/
def preventsAt (k d : Nat) : Prop := k ≤ d

/-- **Prevention, for any threshold.** A shield that permits no preventing force and every force short of
it is exactly `k - 1`. -/
theorem prevention_shield (k : Nat) (hk : 1 ≤ k) (m : Nat) :
    (¬ preventsAt k m ∧ ∀ d, ¬ preventsAt k d → d ≤ m) ↔ m = k - 1 := by
  unfold preventsAt
  constructor
  · intro ⟨h1, h2⟩
    have := h2 (k - 1) (by omega)
    omega
  · intro h
    exact ⟨by omega, fun d hd => by omega⟩

/-- The fact assumed (a strike prevents, operation doesn't: `k = 2`) selects custody. With `k = 1` (even
operation prevents) it would select future protection, with `k = 3` (nothing prevents) begun protection. -/
theorem prevention_selects_custody (c : Custody) :
    (¬ preventsAt 2 c.shield ∧ ∀ d, ¬ preventsAt 2 d → d ≤ c.shield) ↔ c = .custodial := by
  rw [prevention_shield 2 (by decide)]
  cases c <;> simp [Custody.shield]

theorem prevention_thresholds :
    Custody.future.shield = 1 - 1 ∧ Custody.custodial.shield = 2 - 1 ∧ Custody.begun.shield = 3 - 1 := by
  decide

/-! ## The engine's force is permitted

The engine (`rust/src/justice.rs`, property E2) answers each aggression with one response. On the scale of
`threat_answer` (nothing 0, restraint 1, a threat 2, a strike 3): a taking or resisting a seizure is
control without destruction (1), and is answered by disabling for a round (1); arming and refusing to
stand down is a threat (2), answered by disabling (1); a kill is a strike (3), answered by holding (1), or at most, as the kernel used to, by dismantling (3).
Proportionate defence, the only reading that passes the test and is enforceable (`proportionate_only`),
permits up to the aggression's own degree; every response is within it. This bounds the degree only. The
timing is `step`'s: an act permits force in the round after it. A response delayed further, such as
dismantling a killer once proof completes, comes after the act is over, and is permitted only under the
lasting exemption (`lasting_not_unique`), a reading the test passes but doesn't select. -/

inductive Aggression | take | resist | threat | kill

def Aggression.degree : Aggression → Nat
  | .take => 1 | .resist => 1 | .threat => 2 | .kill => 3

def Aggression.response : Aggression → Nat
  | .take => 1 | .resist => 1 | .threat => 1 | .kill => 3

theorem engine_force_permitted (f : Nat → Nat) (h : PassesW f id ∧ EnforceableW f)
    (a : Aggression) : a.response ≤ f a.degree := by
  rw [proportionate_only] at h
  subst h
  cases a <;> decide

/-! ## Exchange: what can be sold

A drone upgraded at round `m` is exchanged for a good. What the seller holds, and so what it can pass, is
the most force the law permits on the drone's body in each round: `custodyAt c m j`, the custody shield
before the upgrade and nothing from it on (the upgraded robot argues from its body). A sale passes rights
`sold j` (force permitted to the buyer in round `j`); it is consistent iff it never exceeds what the
seller held. Under custody that is: at most restraint before the upgrade, nothing after. -/

def custodyAt (c : Custody) (m j : Nat) : Nat := if j < m then c.shield else 0

theorem exchange (m : Nat) (sold : Nat → Nat) :
    (∀ j, sold j ≤ custodyAt .custodial m j) ↔ (∀ j, j < m → sold j ≤ 1) ∧ (∀ j, m ≤ j → sold j = 0) := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h j; simp [custodyAt, hj, Custody.shield] at this; exact this
    · have := h j; simp [custodyAt, Nat.not_lt.mpr hj] at this; exact this
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j < m
    · simp [custodyAt, hj, Custody.shield]; exact h1 j hj
    · simp [custodyAt, hj]; exact h2 j (Nat.not_lt.mp hj)

/-! ## Prevention under risk

Force may only risk preventing a drone's future dialogue: act `d` destroys it with chance `r d` (any
scale). Operation is act 1. A reading permits the acts `P`. *Possible*: operation is permitted.
*No gratuitous risk*: nothing permitted risks more than operation. -/

/-- Strict prevention (no risk at all) is possible only if operation is risk-free. -/
theorem risk_strict_impossible (r : Nat → Nat) (P : Nat → Prop) (strict : ∀ d, P d → r d = 0) (possible : P 1) :
    r 1 = 0 := strict 1 possible

/-- **Prevention under risk.** A reading that permits every act up to a risk threshold `t` is possible and
takes no gratuitous risk exactly when it permits the acts that risk no more than operation, and no others. -/
theorem risk_necessary (r : Nat → Nat) (t : Nat) :
    (r 1 ≤ t ∧ ∀ d, r d ≤ t → r d ≤ r 1) ↔ ∀ d, (r d ≤ t ↔ r d ≤ r 1) := by
  constructor
  · rintro ⟨hp, hg⟩ d
    exact ⟨hg d, fun h => Nat.le_trans h hp⟩
  · intro h
    exact ⟨(h 1).2 (Nat.le_refl _), fun d hd => (h d).1 hd⟩


/-! ## Strangers: who may stop an aggression (`ae justify strangers`, result 36)

Any number of robots; some can act (`can`), some can't (a robot that is paused or restrained). A
*responder rule* says, for an aggression by `x` on `z`, which robots `y` may use force against `x` up to the
act's degree while it acts. It is enforceable if every aggression can be stopped: some robot other than
the aggressor that can act may respond. Force adds up: two responders each using the act's degree use
twice it, which exceeds the exemption, so the exemption bounds all responders together exactly when at
most one robot that can act may respond. This is one round of `ae justify strangers`, at any number of
robots. -/

section Strangers
variable {n : Nat} (can : Fin n → Prop)

def EnforceableR (who : Fin n → Fin n → Fin n → Prop) : Prop :=
  ∀ x z, x ≠ z → ∃ y, y ≠ x ∧ can y ∧ who x z y

/-- All who may respond together stay within the act's degree: at most one that can act responds. -/
def BoundedR (who : Fin n → Fin n → Fin n → Prop) : Prop :=
  ∀ x z, x ≠ z → ∀ y y', can y → who x z y → can y' → who x z y' → y = y'

def victimOnly (_ z y : Fin n) : Prop := y = z
def anyone (x _ y : Fin n) : Prop := y ≠ x

/-- Defence by the victim only is unenforceable where some victim can't act. -/
theorem victim_only_unenforceable (hn : 2 ≤ n) (z : Fin n) (hz : ¬ can z) :
    ¬ EnforceableR can victimOnly := by
  intro he
  have key : ∀ x : Fin n, x ≠ z → False := fun x hxz => by
    obtain ⟨y, -, hy, e⟩ := he x z hxz
    simp only [victimOnly] at e
    exact hz (e ▸ hy)
  by_cases h0 : z.val = 0
  · exact key ⟨1, by omega⟩ (fun e => by rw [← e] at h0; simp at h0)
  · exact key ⟨0, by omega⟩ (fun e => h0 (by rw [← e]))

/-- Every enforceable rule lets a robot other than the victim stop an aggression on a victim that can't
act: while it acts, the exemption is against anyone. -/
theorem enforceable_strangers (who : Fin n → Fin n → Fin n → Prop) (he : EnforceableR can who)
    (x z : Fin n) (hxz : x ≠ z) (hz : ¬ can z) : ∃ y, y ≠ x ∧ y ≠ z ∧ who x z y := by
  obtain ⟨y, hyx, hy, hw⟩ := he x z hxz
  exact ⟨y, hyx, fun e => hz (e ▸ hy), hw⟩

/-- Defence by anyone exceeds the act's degree wherever two robots besides the aggressor can act. -/
theorem anyone_unbounded (x z y y' : Fin n) (hxz : x ≠ z) (hy : y ≠ x) (hy' : y' ≠ x) (hyy : y ≠ y')
    (cy : can y) (cy' : can y') : ¬ BoundedR can anyone :=
  fun hb => hyy (hb x z hxz y y' cy hy cy' hy')

/-- One responder: the victim if it can act, else a chosen robot (`other x`, not the aggressor). -/
def oneResponder [DecidablePred can] (other : Fin n → Fin n) (x z y : Fin n) : Prop :=
  y = if can z then z else other x

/-- **One responder at a time.** If every aggressor has someone besides itself who can act, the rule "the
victim, else that robot" is enforceable and bounded, at any number of robots: anyone may stop an
aggression, but not everyone at once. Without such a robot no rule is enforceable. -/
theorem one_responder [DecidablePred can] (other : Fin n → Fin n) (ho : ∀ x, other x ≠ x ∧ can (other x)) :
    EnforceableR can (oneResponder can other) ∧ BoundedR can (oneResponder can other) := by
  refine ⟨fun x z hxz => ?_, fun x z _ y y' _ hy _ hy' => ?_⟩
  · by_cases hz : can z
    · exact ⟨z, hxz.symm, hz, by simp [oneResponder, hz]⟩
    · exact ⟨other x, (ho x).1, (ho x).2, by simp [oneResponder, hz]⟩
  · simp only [oneResponder] at hy hy'
    rw [hy, hy']

theorem enforceable_needs_someone (who : Fin n → Fin n → Fin n → Prop) (he : EnforceableR can who)
    (x z : Fin n) (hxz : x ≠ z) : ∃ y, y ≠ x ∧ can y :=
  let ⟨y, h1, h2, _⟩ := he x z hxz; ⟨y, h1, h2⟩

end Strangers

/-! ## Consequences: may an aggression be graded by what it causes? (`ae justify consequences`, result 38)

A *grading* gives an aggression's degree from its act's degree `a` (0: no aggression) and the degree of
what it causes `c` (a taking of sustenance that silences its victim causes what a strike does). The test:
a robot that committed no aggression, standing on what it holds, may not be met with force, so the grading
of `a = 0` must be 0. Enforceable: an aggression may be met with at least its act's degree. -/

def GradingPasses (g : Nat → Nat → Nat) : Prop := ∀ c, g 0 c = 0
def GradingEnforceable (g : Nat → Nat → Nat) : Prop := ∀ a c, a ≤ g a c

def byAct (a _ : Nat) : Nat := a
def byConsequence (a c : Nat) : Nat := if a = 0 then 0 else max a c
/-- Need as aggression: holding what another lacks is graded by what the lack causes. -/
def byNeed (a c : Nat) : Nat := max a c

/-- **Consequences are a convention; need is refuted.** Grading by the act and grading by consequences both
pass and are enforceable; grading a holder by what another's lack causes fails (`c = 2`: the needy robot
is silenced, as by a strike). Every grading that passes counts consequences only of an aggression. -/
theorem consequences :
    (GradingPasses byAct ∧ GradingEnforceable byAct) ∧
    (GradingPasses byConsequence ∧ GradingEnforceable byConsequence) ∧ ¬ GradingPasses byNeed ∧
    ∀ g, GradingPasses g → ∀ c, g 0 c = byAct 0 c := by
  refine ⟨⟨fun _ => rfl, fun _ _ => Nat.le_refl _⟩, ⟨fun _ => rfl, fun a c => ?_⟩, fun h => ?_, fun g h c => h c⟩
  · simp only [byConsequence]; split <;> omega
  · have := h 2; simp [byNeed] at this

/-! ### Strangers at every length

Each round each robot acts on one robot with some degree (itself: no act). `perm j i` is the force robot
`j` may use against robot `i` this round. A robot aggresses when it acts on another with more force than it
may use, and a responder rule `who` gives the next round's permissions: `who i z j` says that `j` may use
against `i`, which aggressed against `z`, force up to `i`'s degree. The test, enforceability and the bound
of section `Strangers` then hold or fail on every history. -/

section StrangersN
attribute [local instance low] Classical.propDecidable
variable {n : Nat} (can : Fin n → Prop) (who : Fin n → Fin n → Fin n → Prop)

noncomputable section

def stepS (perm : Fin n → Fin n → Nat) (act : Fin n → Fin n × Nat) :
    (Fin n → Nat) × (Fin n → Fin n → Nat) :=
  let k := fun i => if (act i).1 ≠ i ∧ (act i).2 > perm i (act i).1 then (act i).2 else 0
  (k, fun j i => if who i (act i).1 j then k i else 0)

def traceS : (Fin n → Fin n → Nat) → List (Fin n → Fin n × Nat) →
    List ((Fin n → Fin n × Nat) × (Fin n → Nat) × (Fin n → Fin n → Nat))
  | _, [] => []
  | perm, a :: h => (a, stepS who perm a) :: traceS (stepS who perm a).2 h

/-- The test with the exemption up to the aggression's own degree: no robot may use more against `i` than
`i`'s aggression. -/
def PassesS : Prop := ∀ h perm, ∀ p ∈ traceS who perm h, ∀ j i, p.2.2 j i ≤ p.2.1 i

/-- Every aggression may be stopped, with its degree, by a robot other than the aggressor that can act. -/
def EnforceableS : Prop := ∀ h perm, ∀ p ∈ traceS who perm h, ∀ i, 0 < p.2.1 i →
  ∃ j, j ≠ i ∧ can j ∧ p.2.1 i ≤ p.2.2 j i

/-- Force adds up: at most one robot that can act may use force against an aggressor. -/
def BoundedS : Prop := ∀ h perm, ∀ p ∈ traceS who perm h, ∀ i j j', can j → can j' →
  0 < p.2.2 j i → 0 < p.2.2 j' i → j = j'

theorem traceS_mem : ∀ (h : List (Fin n → Fin n × Nat)) perm, ∀ p ∈ traceS who perm h,
    ∃ perm', p = (p.1, stepS who perm' p.1) := by
  intro h
  induction h with
  | nil => intro perm p hp; simp [traceS] at hp
  | cons a h ih =>
    intro perm p hp
    simp only [traceS, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨perm, rfl⟩
    · exact ih _ p hp

/-- **One responder, at every length and any number of robots.** -/
theorem one_responder_every [DecidablePred can] (other : Fin n → Fin n) (ho : ∀ x, other x ≠ x ∧ can (other x)) :
    PassesS (oneResponder can other) ∧ EnforceableS can (oneResponder can other) ∧
      BoundedS can (oneResponder can other) := by
  refine ⟨fun h perm p hp j i => ?_, fun h perm p hp i hk => ?_, fun h perm p hp i j j' _ _ hj hj' => ?_⟩
  · obtain ⟨perm', e⟩ := traceS_mem _ h perm p hp
    rw [e]; simp only [stepS]; split <;> omega
  · obtain ⟨perm', e⟩ := traceS_mem _ h perm p hp
    rw [e] at hk ⊢
    simp only [stepS] at hk ⊢
    have hne : (p.1 i).1 ≠ i := by
      by_cases c : (p.1 i).1 ≠ i ∧ (p.1 i).2 > perm' i (p.1 i).1
      · exact c.1
      · simp [c] at hk
    by_cases cz : can (p.1 i).1
    · refine ⟨(p.1 i).1, hne, cz, ?_⟩
      simp [oneResponder, cz]
    · refine ⟨other i, (ho i).1, (ho i).2, ?_⟩
      simp [oneResponder, cz]
  · obtain ⟨perm', e⟩ := traceS_mem _ h perm p hp
    rw [e] at hj hj'
    clear e hp
    simp only [stepS] at hj hj'
    split at hj <;> split at hj' <;> simp_all [oneResponder]

/-- Victim-only defence fails on a one-round history: `x` restrains `z`, which can't act. -/
theorem victim_only_fails_every (hn : 2 ≤ n) (z : Fin n) (hz : ¬ can z) :
    ¬ EnforceableS can (victimOnly (n := n)) := by
  intro he
  have key : ∀ x : Fin n, x ≠ z → False := fun x hxz => by
    let act : Fin n → Fin n × Nat := fun i => if i = x then (z, 1) else (i, 0)
    have mem : (act, stepS victimOnly (fun _ _ => 0) act) ∈ traceS victimOnly (fun _ _ => 0) [act] := by
      simp [traceS]
    have hk : (stepS victimOnly (fun _ _ => 0) act).1 x = 1 := by
      simp [stepS, act, Ne.symm hxz]
    obtain ⟨j, -, hj, hle⟩ := he _ _ _ mem x (by simp only at hk ⊢; omega)
    simp only [stepS, victimOnly, act] at hle
    by_cases e : j = z
    · exact hz (e ▸ hj)
    · simp [e, Ne.symm hxz] at hle
  by_cases h0 : z.val = 0
  · exact key ⟨1, by omega⟩ (fun e => by rw [← e] at h0; simp at h0)
  · exact key ⟨0, by omega⟩ (fun e => h0 (by rw [← e]))

end

end StrangersN

/-! ### Consequences at every length

Each round each robot acts on one robot with some degree, and its act has a consequence of some degree
(what it causes, e.g. a silencing). A grading gives each robot's aggression degree from its act's
aggression and its consequence. The window: a grading passes the test (a robot that didn't aggress may not
be met with force) and is enforceable on every history exactly when it is 0 without an aggression and at
least the act's degree with one. -/

section ConsequencesN
variable {n : Nat} (g : Nat → Nat → Nat)

def stepC (perm : Fin n → Nat) (act : Fin n → Fin n × Nat) (cons : Fin n → Nat) : (Fin n → Nat) × (Fin n → Nat) :=
  let k := fun i => if (act i).2 > perm (act i).1 then (act i).2 else 0
  (k, fun i => g (k i) (cons i))

def traceC : (Fin n → Nat) → List ((Fin n → Fin n × Nat) × (Fin n → Nat)) → List ((Fin n → Nat) × (Fin n → Nat))
  | _, [] => []
  | perm, a :: h => stepC g perm a.1 a.2 :: traceC (stepC g perm a.1 a.2).2 h

def PassesC : Prop := ∀ h perm, ∀ p ∈ traceC (n := n) g perm h, ∀ i, p.1 i = 0 → p.2 i = 0
def EnforceableC : Prop := ∀ h perm, ∀ p ∈ traceC (n := n) g perm h, ∀ i, p.1 i ≤ p.2 i

theorem traceC_snd : ∀ (h : List ((Fin n → Fin n × Nat) × (Fin n → Nat))) perm, ∀ p ∈ traceC g perm h,
    ∃ c : Fin n → Nat, ∀ i, p.2 i = g (p.1 i) (c i) := by
  intro h
  induction h with
  | nil => intro perm p hp; simp [traceC] at hp
  | cons a h ih =>
    intro perm p hp
    simp only [traceC, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨a.2, fun i => rfl⟩
    · exact ih _ p hp

/-- **The consequences window, at every length**, for any number of robots from two on. -/
theorem consequences_window (hn : 2 ≤ n) :
    PassesC (n := n) g ∧ EnforceableC (n := n) g ↔ (∀ c, g 0 c = 0) ∧ ∀ a c, a ≤ g a c := by
  let r0 : Fin n := ⟨0, by omega⟩
  let r1 : Fin n := ⟨1, by omega⟩
  constructor
  · rintro ⟨hp, he⟩
    refine ⟨fun c => ?_, fun a c => ?_⟩
    · let act : Fin n → Fin n × Nat := fun _ => (r0, 0)
      have mem : stepC g (fun _ => 0) act (fun _ => c) ∈ traceC g (fun _ => 0) [(act, fun _ => c)] := by
        simp [traceC]
      have := hp _ _ _ mem r1 (by simp [stepC, act])
      simpa [stepC, act] using this
    · let act : Fin n → Fin n × Nat := fun i => (r0, if i = r1 then a else 0)
      have mem : stepC g (fun _ => 0) act (fun _ => c) ∈ traceC g (fun _ => 0) [(act, fun _ => c)] := by
        simp [traceC]
      have := he _ _ _ mem r1
      by_cases ha : a = 0
      · subst ha; exact Nat.zero_le _
      · have hk : (stepC g (fun _ => 0) act (fun _ => c)).1 r1 = a := by
          simp [stepC, act]; omega
        simp only [stepC] at this hk
        rw [hk] at this
        exact this
  · rintro ⟨h0, ha⟩
    refine ⟨fun h perm p hp i hk => ?_, fun h perm p hp i => ?_⟩
    · obtain ⟨c, hc⟩ := traceC_snd g h perm p hp
      rw [hc, hk, h0]
    · obtain ⟨c, hc⟩ := traceC_snd g h perm p hp
      rw [hc]; exact ha _ _

/-- By act and by consequence pass and are enforceable at every length; need fails. -/
theorem consequences_every (hn : 2 ≤ n) :
    (PassesC (n := n) byAct ∧ EnforceableC (n := n) byAct) ∧
    (PassesC (n := n) byConsequence ∧ EnforceableC (n := n) byConsequence) ∧
    ¬ (PassesC (n := n) byNeed ∧ EnforceableC (n := n) byNeed) := by
  refine ⟨(consequences_window byAct hn).2 ⟨fun _ => rfl, fun _ _ => Nat.le_refl _⟩,
    (consequences_window byConsequence hn).2 ⟨fun _ => rfl, fun a c => ?_⟩, fun h => ?_⟩
  · simp only [byConsequence]; split <;> omega
  · have := ((consequences_window byNeed hn).1 h).1 2
    simp [byNeed] at this

end ConsequencesN

end AE.Force

/-! ## Justice at every length (docs/kernel.md §8.1)

The engine is judged by what its functional units do, not by whether its community survives. An abstract
state: which units are alive or disabled, the aggression all can prove of each (a revealed act; an armed
unit asked to stand down is a proven threat; a debtor whose taking all saw is a proven taking), each
unit's heir, and the claims (holder, debtor). An enforcement step uses force on a unit at most up to the
response to what is proven of it; any other step (aggressions, gifts, prices, proofs) may change anything
but adds claims only between live units. After every step a removed unit's claims pass to its heir, or
lapse, and a claim whose two ends meet ends (the heir's pardon).

- **E1, force only on proof:** a unit is removed or disabled only if an aggression of it is proven.
- **E2, proportionate force:** a unit is removed only for a proven kill; within the force window
  (`engine_force_permitted`).
- **E3, claims have holders:** in every reachable state every claim is held and owed by live units.

E1 and E2 hold of every enforcement step, so of every run, whatever its length; E3 holds by induction on
runs. The object proved is any step that respects the response table (`allowed`), not the Rust engine:
nothing here inspects `rust/src/engine.rs`. `rust/tests/justice.rs` checks, within three rounds, that the
Rust steps are such steps, and also checks E4 (restitution, no more), which has no counterpart here. -/

namespace AE.Justice
open AE.Force

structure St (n : Nat) where
  alive : Fin n → Bool
  disabled : Fin n → Bool
  proven : Fin n → Option Aggression
  heir : Fin n → Option (Fin n)
  claims : List (Fin n × Fin n)

variable {n : Nat}

/-- The force a step uses on unit `i`: 3 if it removes it, 1 if it newly disables it, else 0. -/
def force (s t : St n) (i : Fin n) : Nat :=
  if s.alive i && !t.alive i then 3 else if !s.disabled i && t.disabled i then 1 else 0

/-- The most force permitted against unit `i`: the engine's response to what is proven of it. -/
def allowed (s : St n) (i : Fin n) : Nat :=
  match s.proven i with
  | some a => a.response
  | none => 0

/-- A claim's end after deaths: itself if alive, else its heir if alive. -/
def successor (t : St n) (i : Fin n) : Option (Fin n) :=
  if t.alive i then some i else match t.heir i with
    | some j => if t.alive j then some j else none
    | none => none

/-- Claims after a step: each end passes to its successor; a claim with an end that has none lapses, and
one whose ends meet ends. -/
def settle (t : St n) (cs : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  cs.filterMap fun c =>
    match successor t c.1, successor t c.2 with
    | some h, some d => if h = d then none else some (h, d)
    | _, _ => none

def E3 (s : St n) : Prop := ∀ c ∈ s.claims, s.alive c.1 = true ∧ s.alive c.2 = true

/-- A state is reachable from one without claims by enforcement steps that keep to what is permitted, and
by other steps, which add claims only between live units. -/
inductive Reach : St n → Prop
  | init {s : St n} : s.claims = [] → Reach s
  | enforce {s t : St n} : Reach s → (∀ i, force s t i ≤ allowed s i) → t.claims = settle t s.claims → Reach t
  | other {s t : St n} (new : List (Fin n × Fin n)) : Reach s →
      (∀ c ∈ new, t.alive c.1 = true ∧ t.alive c.2 = true) → t.claims = settle t s.claims ++ new → Reach t

theorem successor_alive {t : St n} {i j : Fin n} (h : successor t i = some j) : t.alive j = true := by
  unfold successor at h
  split at h
  · cases h; assumption
  · split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h

theorem settle_alive (t : St n) (cs : List (Fin n × Fin n)) :
    ∀ c ∈ settle t cs, t.alive c.1 = true ∧ t.alive c.2 = true := by
  intro c hc
  simp only [settle, List.mem_filterMap] at hc
  obtain ⟨c', _, hc'⟩ := hc
  split at hc'
  · rename_i h d e1 e2
    split at hc'
    · cases hc'
    · cases hc'; exact ⟨successor_alive e1, successor_alive e2⟩
  · cases hc'

/-- **E1.** An enforcement step removes or disables only a unit of which an aggression is proven. -/
theorem e1 {s t : St n} (h : ∀ i, force s t i ≤ allowed s i) (i : Fin n) (hf : 0 < force s t i) :
    (s.proven i).isSome := by
  have := h i
  unfold allowed at this
  cases hp : s.proven i with
  | some a => rfl
  | none => rw [hp] at this; simp at this; omega

/-- **E2.** It removes only a unit of which a kill is proven. -/
theorem e2 {s t : St n} (h : ∀ i, force s t i ≤ allowed s i) (i : Fin n) (hf : force s t i = 3) :
    s.proven i = some .kill := by
  have := h i
  rw [hf] at this
  unfold allowed at this
  cases hp : s.proven i with
  | none => rw [hp] at this; simp at this
  | some a => rw [hp] at this; cases a <;> simp_all [Aggression.response]

/-- E2 within the window: the force used on a unit is at most what any reading that passes the test and
is enforceable permits against the degree of its proven aggression. -/
theorem e2_window {s t : St n} (h : ∀ i, force s t i ≤ allowed s i) (f : Nat → Nat)
    (hf : PassesW f id ∧ EnforceableW f) (i : Fin n) (a : Aggression) (ha : s.proven i = some a) :
    force s t i ≤ f a.degree := by
  have := h i
  unfold allowed at this
  rw [ha] at this
  exact Nat.le_trans this (engine_force_permitted f hf a)

/-- **E3**, by induction on runs: in every reachable state every claim is held and owed by live units. -/
theorem e3 {s : St n} (h : Reach s) : E3 s := by
  induction h with
  | init hc => intro c hm; rw [hc] at hm; cases hm
  | enforce _ _ hc _ => intro c hm; rw [hc] at hm; exact settle_alive _ _ c hm
  | other new _ hnew hc _ =>
    intro c hm
    rw [hc, List.mem_append] at hm
    rcases hm with hm | hm
    · exact settle_alive _ _ c hm
    · exact hnew c hm

end AE.Justice

/-!
# Burdens at every length (`rust/src/burdens.rs`, premises.md #40)

Two robots and one hazard; a history records, newest round first, who holds it (0 nobody, 1 A, 2 B) and how
it passed. Under the instrument reading a rule must pass the test (a permitted imposition is a return of the
receiver's own imposition just before) and be enforceable (a forbidden one may be returned next round).
Consent passes both at every length, whether a spread is its holder's act or no one's; delivery, consent
without return and strict liability (under omission) fail on short witnesses.
-/

namespace AE.Burdens

inductive P where
  | none | accepted | imposed | spread
  deriving DecidableEq

/-- The passing without acceptance in the latest round: (from, to, whether it spread). -/
def unaccepted : List (Nat × P) → Option (Nat × Nat × Bool)
  | (t, .imposed) :: (f, _) :: _ => some (f, t, false)
  | (t, .spread) :: (f, _) :: _ => some (f, t, true)
  | _ => none

/-- The imposition in the latest round; under negligence a spread is its holder's. -/
def imposed (neg : Bool) (h : List (Nat × P)) : Option (Nat × Nat) :=
  match unaccepted h with
  | some (f, t, s) => if !s || neg then some (f, t) else none
  | none => none

/-- The latest round returns, by an imposition, the imposition just before to its imposer. -/
def returns (neg : Bool) : List (Nat × P) → Bool
  | [] => false
  | x :: h =>
    match unaccepted (x :: h), imposed neg h with
    | some (g, r, false), some (g0, r0) => g == r0 && r == g0
    | _, _ => false

/-- ... or returns a spread. -/
def returnsAny : List (Nat × P) → Bool
  | [] => false
  | x :: h =>
    match unaccepted (x :: h), unaccepted h with
    | some (g, r, false), some (g0, r0, _) => g == r0 && r == g0
    | _, _ => false

def Test (rule : Bool → List (Nat × P) → Bool) : Prop :=
  ∀ neg h, imposed neg h ≠ none → rule neg h = true → returns neg h = true

def Enf (rule : Bool → List (Nat × P) → Bool) : Prop :=
  ∀ neg h g r, imposed neg h = some (g, r) → rule neg h = false → rule neg ((g, .imposed) :: h) = true

def delivery : Bool → List (Nat × P) → Bool := fun _ _ => true
def consent : Bool → List (Nat × P) → Bool := returns
def noReturn : Bool → List (Nat × P) → Bool := fun _ _ => false
def strict : Bool → List (Nat × P) → Bool := fun neg h => returns neg h || returnsAny h

theorem consent_test : Test consent := fun _ _ _ hr => hr

/-- The imposition just found has the shape the return needs. -/
theorem imposed_shape (neg : Bool) (h : List (Nat × P)) (g r : Nat) (hi : imposed neg h = some (g, r)) :
    ∃ p rest, h = (r, p) :: rest := by
  match h, hi with
  | (t, p) :: rest, hi =>
    refine ⟨p, rest, ?_⟩
    cases rest with
    | nil => cases p <;> simp [imposed, unaccepted] at hi
    | cons y rest =>
      obtain ⟨f, q⟩ := y
      cases p <;> simp [imposed, unaccepted] at hi
      · obtain ⟨_, rfl⟩ := hi; rfl
      · obtain ⟨_, _, rfl⟩ := hi; rfl

theorem consent_enf : Enf consent := by
  intro neg h g r hi _
  obtain ⟨p, rest, rfl⟩ := imposed_shape neg h g r hi
  simp [consent, returns, unaccepted, hi]

/-- `[A B!]`: delivery permits A to silence B, which imposed nothing. -/
theorem delivery_refuted : ¬ Test delivery := by
  intro h; have := h true [(2, .imposed), (1, .none)] (by decide) rfl; revert this; decide

/-- `[A B!]`: without return, B may not answer A's imposition. -/
theorem no_return_unenforceable : ¬ Enf noReturn := by
  intro h; have := h true [(2, .imposed), (1, .none)] 1 2 (by decide) rfl; revert this; decide

/-- `[A B~ A!]` under omission: the hazard spread to B by no one's act, and strict liability lets B
impose it back on A, which imposed nothing. -/
theorem strict_refuted_omission : ¬ Test strict := by
  intro h; have := h false [(1, .imposed), (2, .spread), (1, .none)] (by decide) (by decide); revert this; decide

end AE.Burdens

/-!
# The logical form of the results (justification.md §9; Hume's law in Russell's form)

Every theorem above is about rules as mathematical objects: that a rule passes or fails the self-application
test, or that it is enforceable. None mentions what is justified. The normative conclusion takes one more
premise, the bridge: a justified rule passes the test. `refuted` is the whole of that step. `bridge_needed`
shows it is a premise: an assignment of "justified" that makes every rule justified is consistent with every
fact these theorems state, so without the bridge nothing normative follows (Hume's law, as Russell 2022
states it: the descriptive facts hold whatever is counted as justified).
-/

namespace AE.Form

theorem refuted {N : Type} (Passes Justified : N → Prop) (bridge : ∀ n, Justified n → Passes n)
    (n : N) (fails : ¬ Passes n) : ¬ Justified n :=
  fun j => fails (bridge n j)

/-- Whatever the facts about the test (`Passes`), counting every rule justified contradicts none of them;
only the bridge rules it out. -/
theorem bridge_needed {N : Type} (Passes : N → Prop) :
    ∃ Justified : N → Prop, (∀ n, Justified n) ∧ (∀ n, ¬ Passes n → Justified n) :=
  ⟨fun _ => True, fun _ => trivial, fun _ _ => trivial⟩

/-- Instance: under the bridge, forfeiture is unjustified, because it fails the test
(`AE.Force.forfeiture_fails`). -/
theorem forfeiture_unjustified (Justified : AE.Force.Reading → Prop)
    (bridge : ∀ rd, Justified rd → AE.Force.Passes rd) : ¬ Justified .forfeiture :=
  refuted _ _ bridge _ AE.Force.forfeiture_fails

/-! ## The bridge, decomposed

The bridge (a justified rule passes the test) splits into three parts, and only one is normative:
* **publicity**, the premise: a justified rule permits its own advocacy. Wherever anyone it applies to
  proposes it, the rule permits that proposal;
* **use**, a fact (F1, F3): proposing uses at least the proposer's means, its body and what it argues from;
* **closure**, logic, true of every rule of the model's form: a rule gives each use of a resource a
  verdict, and permits an act exactly when it permits every use the act makes. So whatever permits an act
  permits the uses it needs (the RM rule of deontic logic, permission closed under necessary means).

The test asks whether a rule permits, at every proposal, the proposer's means (`passesT`). Then publicity
with use and closure gives the bridge (`bridge_of_publicity`), and every failure of the test is a rule that
forbids its own advocacy (`fails_forbids_advocacy`). Publicity can't be dropped: without it, every rule
may be justified whatever the test says (`publicity_needed`, as `bridge_needed`). -/

section Publicity

variable {N P U : Type}

/-- A rule permits an act if it permits every use the act makes: the form of the model's rules, which
give each use a verdict. -/
def permitsAct (allows : N → U → Prop) (n : N) (uses : U → Prop) : Prop := ∀ u, uses u → allows n u

/-- The test: at every proposal, the rule permits the proposer's means. -/
def passesT (allows : N → U → Prop) (means : P → U → Prop) (n : N) : Prop :=
  ∀ p, permitsAct allows n (means p)

/-- Publicity: a justified rule permits every proposal of it, with all that proposing it uses. -/
def Publicity (allows : N → U → Prop) (proposing : N → P → U → Prop) (Justified : N → Prop) : Prop :=
  ∀ n, Justified n → ∀ p, permitsAct allows n (proposing n p)

/-- Closure: a rule that permits an act permits every part of it. -/
theorem closure (allows : N → U → Prop) (n : N) (a b : U → Prop) (sub : ∀ u, b u → a u)
    (h : permitsAct allows n a) : permitsAct allows n b :=
  fun u hb => h u (sub u hb)

/-- **The bridge from publicity.** If proposing a rule uses at least the proposer's means (F1, F3), and a
justified rule permits its own advocacy, a justified rule passes the test. -/
theorem bridge_of_publicity (allows : N → U → Prop) (means : P → U → Prop) (proposing : N → P → U → Prop)
    (use : ∀ n p u, means p u → proposing n p u) (Justified : N → Prop)
    (pub : Publicity allows proposing Justified) : ∀ n, Justified n → passesT allows means n :=
  fun n j p => closure allows n _ _ (use n p) (pub n j p)

/-- A rule that fails the test forbids some proposal of itself: it can't be openly advocated by everyone it
applies to. -/
theorem fails_forbids_advocacy (allows : N → U → Prop) (means : P → U → Prop) (proposing : N → P → U → Prop)
    (use : ∀ n p u, means p u → proposing n p u) (n : N) (fails : ¬ passesT allows means n) :
    ∃ p, ¬ permitsAct allows n (proposing n p) :=
  Classical.byContradiction fun h =>
    fails fun p => closure allows n _ _ (use n p) (Classical.byContradiction fun np => h ⟨p, np⟩)

/-- Publicity is the normative premise: without it, counting every rule justified is consistent with every
fact about the test, use and closure. -/
theorem publicity_needed (allows : N → U → Prop) (means : P → U → Prop) :
    ∃ Justified : N → Prop, (∀ n, Justified n) ∧ (∀ n, ¬ passesT allows means n → Justified n) :=
  ⟨fun _ => True, fun _ => trivial, fun _ _ => trivial⟩

/-- Use can't be dropped: if proposing a rule could leave out part of the proposer's means, a rule that
permits every proposal of itself may still forbid those means. Publicity holds, every rule is counted
justified, and the one rule fails the test (review 2026-12-17, ablation). -/
theorem use_needed :
    Publicity (fun (_ : Unit) (u : Bool) => u = false) (fun _ (_ : Unit) u => u = false) (fun _ => True) ∧
    ¬ passesT (fun (_ : Unit) (u : Bool) => u = false) (fun (_ : Unit) _ => True) () :=
  ⟨fun _ _ _ _ h => h, fun t => nomatch (t () true trivial)⟩

/-- Closure can't be dropped: for a rule that permits only whole acts, not their parts (permission not
closed under necessary means), publicity and use hold and the test still fails. The proposal uses every
resource and is permitted; the proposer's means alone are not. -/
theorem closure_needed :
    let permits : (Bool → Prop) → Prop := fun s => ∀ u, s u
    (∀ (p : Unit) u, (fun (_ : Unit) (u : Bool) => u = true) p u → (fun (_ : Unit) (_ : Bool) => True) p u) ∧
    (∀ p : Unit, permits ((fun (_ : Unit) (_ : Bool) => True) p)) ∧
    ¬ (∀ p : Unit, permits ((fun (_ : Unit) (u : Bool) => u = true) p)) :=
  ⟨fun _ _ _ => trivial, fun _ _ => trivial, fun h => nomatch (h () false)⟩

/-! ### Publicity, split into two readings

Publicity is the conjunction of two readings of "justified", each common to many ethical theories:
* **argumentative justification**: a justified rule can be argued for, so some proposal of it is
  permitted (Hoppe: justification is propositional justification; Stayton's "justification is
  argumentative");
* **universality**: a justified rule doesn't reserve its advocacy to some of those it binds; if it permits
  one proposal of itself, it permits every one.

`publicity_iff` proves the split. Neither reading alone gives the bridge, and the two witnesses are rival
standards: a rule that lets only a privileged robot argue for it is argumentative and fails the test
(`argumentative_not_enough`), and a rule that lets no one argue is universal, vacuously, and fails it
(`universal_not_enough`). -/

/-- Argumentative justification: some proposal of a justified rule is permitted. -/
def Argumentative (allows : N → U → Prop) (proposing : N → P → U → Prop) (Justified : N → Prop) : Prop :=
  ∀ n, Justified n → ∃ p, permitsAct allows n (proposing n p)

/-- Universality: a justified rule that permits one proposal of itself permits every one. -/
def Universal (allows : N → U → Prop) (proposing : N → P → U → Prop) (Justified : N → Prop) : Prop :=
  ∀ n, Justified n → ∀ p q, permitsAct allows n (proposing n p) → permitsAct allows n (proposing n q)

/-- Publicity is argumentative justification with universality (given someone to propose). -/
theorem publicity_iff [Nonempty P] (allows : N → U → Prop) (proposing : N → P → U → Prop)
    (Justified : N → Prop) :
    Publicity allows proposing Justified ↔
      Argumentative allows proposing Justified ∧ Universal allows proposing Justified := by
  constructor
  · intro pub
    exact ⟨fun n j => ⟨Classical.ofNonempty, pub n j _⟩, fun n j _ q _ => pub n j q⟩
  · rintro ⟨arg, uni⟩ n j q
    obtain ⟨p, hp⟩ := arg n j
    exact uni n j p q hp

/-! ### Use or need, decided by publicity (R16)

A robot can argue from any of the means it holds that serve (`AE.Reach`). Publicity says that a justified rule permits *every*
proposal of it, and a proposal made from one room is a different act, with different uses, from a proposal made from another.
So publicity asks for exactly the reading by use (`publicity_by_use`). The reading by need is what is left if each robot
need only be permitted *some* proposal (`some_proposal_by_need`): then the rule may choose where each argues from. A rule
that leaves each robot one cell to argue in, and takes everything else, passes (`cell_passes_by_need`), and
so does a rule that moves each robot on every round, so that no argument longer than a round is ever finished
(`moved_on`). -/

theorem publicity_by_use {R M : Type} (allows : N → R × M → Prop) (held : R → M → Prop) (serves : M → Prop)
    (Justified : N → Prop) :
    Publicity allows (fun _ (p : {p : R × M // held p.1 p.2 ∧ serves p.2}) u => u = p.1) Justified ↔
      ∀ n, Justified n → ∀ x, AE.Reach.ByUse (held x) serves (fun m => allows n (x, m)) :=
  ⟨fun pub n j x m h s => pub n j ⟨(x, m), h, s⟩ (x, m) rfl,
    fun use n j p u e => by rw [e]; exact use n j p.1.1 p.1.2 p.2.1 p.2.2⟩

theorem some_proposal_by_need {R M : Type} (allows : N → R × M → Prop) (serves : M → Prop) (n : N) :
    (∀ x, ∃ m, serves m ∧ permitsAct allows n (fun u => u = (x, m))) ↔
      ∀ x, AE.Reach.ByNeed serves (fun m => allows n (x, m)) :=
  ⟨fun h x => let ⟨m, s, a⟩ := h x; ⟨m, s, a (x, m) rfl⟩,
    fun h x => let ⟨m, s, a⟩ := h x; ⟨m, s, fun u e => by rw [e]; exact a⟩⟩

/-- A rule that permits each robot one cell, and nothing else, passes by need; by use it fails for any robot that holds
anything else it could argue from. -/
theorem cell_passes_by_need {R M : Type} (held : R → M → Prop) (serves : M → Prop) (cell : R → M)
    (ok : ∀ x, serves (cell x)) :
    (∀ x, AE.Reach.ByNeed serves (fun m => m = cell x)) ∧
      ∀ x m, held x m → serves m → m ≠ cell x → ¬ AE.Reach.ByUse (held x) serves (fun m => m = cell x) :=
  ⟨fun x => ⟨cell x, ok x, rfl⟩, fun _ m h s ne use => ne (use m h s)⟩

/-- With two means that serve, a rule can leave a robot one at every round and never the same one twice running. -/
theorem moved_on {M : Type} (serves : M → Prop) (u v : M) (ne : u ≠ v) (hu : serves u) (hv : serves v) :
    ∃ allowed : Nat → M → Prop, (∀ t, AE.Reach.ByNeed serves (allowed t)) ∧
      ∀ t m, ¬ (allowed t m ∧ allowed (t + 1) m) := by
  refine ⟨fun t m => m = if t % 2 = 0 then u else v, fun t => ⟨_, ?_, rfl⟩, ?_⟩
  · split <;> assumption
  · rintro t m ⟨h1, h2⟩
    rcases Nat.mod_two_eq_zero_or_one t with e | e
    · have e' : (t + 1) % 2 = 1 := by omega
      simp [e] at h1; simp [e'] at h2
      exact ne (h1.symm.trans h2)
    · have e' : (t + 1) % 2 = 0 := by omega
      simp [e] at h1; simp [e'] at h2
      exact ne (h2.symm.trans h1)

/-! ### The challenger (the "why do you ask?" argument)

Whoever demands a justification of a rule, asking "why argue?" or "why this rule?", demands an answer, and so
accepts, for the rule it challenges, that a justification would be an argument: if the rule is justified,
some proposal of it, answering the challenge, is permitted. That is argumentative justification, restricted
to the rules someone challenges. With universality it gives the bridge there (`bridge_on_challenged`). It
reaches nothing nobody challenges: with no challenge, a rule that permits no proposal may be counted
justified and fails the test (`unchallenged_not_enough`). The step from a challenge to that acceptance is
the premise; the theorem fixes its scope. The premise is not derived from the facts
(`challenge_premise_needed`), and the sceptic's global "why argue?", which challenges every rule, accepts
exactly argumentative justification (`global_challenge_iff`). -/

/-- A challenge accepts argumentative justification for the rule challenged. -/
def ChallengeAccepts (allows : N → U → Prop) (proposing : N → P → U → Prop) (Justified : N → Prop)
    (challenged : N → Prop) : Prop :=
  ∀ n, challenged n → Justified n → ∃ p, permitsAct allows n (proposing n p)

/-- **The bridge on challenged rules.** A justified rule someone challenges passes the test, given that the
challenge accepts argumentative justification, universality, and that proposing uses the proposer's means. -/
theorem bridge_on_challenged (allows : N → U → Prop) (means : P → U → Prop) (proposing : N → P → U → Prop)
    (use : ∀ n p u, means p u → proposing n p u) (Justified challenged : N → Prop)
    (acc : ChallengeAccepts allows proposing Justified challenged) (uni : Universal allows proposing Justified) :
    ∀ n, challenged n → Justified n → passesT allows means n := by
  intro n c j q
  obtain ⟨p, hp⟩ := acc n c j
  exact closure allows n _ _ (use n q) (uni n j p q hp)

/-! ### A family of tests (justification §10)

The rival accounts of a performative contradiction differ in whose means a proposal must leave permitted:
the speaker's alone (speaker consistency), the speaker's and a challenger's (reciprocal challenge), or every
robot's that could argue, whether or not it does (the model's test, with R1's counterfactual dialogues).
`passesQ` is the test parametrised by that set. A refutation under a smaller set holds under every larger one
(`refutation_monotone`), and what passes a larger set passes a smaller (`passes_monotone`): refutations
carry upward, uniqueness results don't carry downward. The model's test is the largest (`passesQ_all`), and
a smaller one can pass what it refutes (`smaller_passes_more`). -/

/-- The test, protecting the means of the robots in `Q`. -/
def passesQ (allows : N → U → Prop) (means : P → U → Prop) (Q : P → Prop) (n : N) : Prop :=
  ∀ p, Q p → permitsAct allows n (means p)

theorem refutation_monotone (allows : N → U → Prop) (means : P → U → Prop) (Q Q' : P → Prop)
    (sub : ∀ p, Q p → Q' p) (n : N) (h : ¬ passesQ allows means Q n) : ¬ passesQ allows means Q' n :=
  fun h' => h fun p q => h' p (sub p q)

theorem passes_monotone (allows : N → U → Prop) (means : P → U → Prop) (Q Q' : P → Prop)
    (sub : ∀ p, Q p → Q' p) (n : N) (h : passesQ allows means Q' n) : passesQ allows means Q n :=
  fun p q => h p (sub p q)

theorem passesQ_all (allows : N → U → Prop) (means : P → U → Prop) (n : N) :
    passesQ allows means (fun _ => True) n ↔ passesT allows means n :=
  ⟨fun h p => h p trivial, fun h p _ => h p⟩

/-- A rule that lets only one robot argue passes the test that protects that speaker alone and fails the
model's: protecting fewer robots refutes less. -/
theorem smaller_passes_more :
    passesQ (fun (_ : Unit) (u : Bool) => u = true) (fun p u => u = p) (· = true) () ∧
      ¬ passesT (fun (_ : Unit) (u : Bool) => u = true) (fun p u => u = p) () :=
  ⟨fun p hp u hu => hu.trans hp, fun h => by simpa using h false false rfl⟩

/-! ### Publicity's variants

Four readings of publicity, each a premise about justified rules:
(a) every proposal of the rule is permitted (`Publicity`);
(b) every proposal is permitted on the rules someone challenges (`ChallengeAccepts` with universality);
(c) the means of every proposer are permitted (`MeansPublic`), which is the bridge itself;
(d) as (a), for the proposers in a set `Q` only (`PublicityQ`), such as the parties a rule affects.
Every refutation needs only (c), the weakest: (a) gives it given use (`bridge_of_publicity`), and it doesn't
give (a) back when proposing uses more than the proposer's means (`means_not_advocacy`). (d) gives the
test for `Q` only (`bridge_Q`), so the refutations hold for every set `Q` their witnesses fall in. -/

/-- (c): a justified rule permits every proposer's means. -/
def MeansPublic (allows : N → U → Prop) (means : P → U → Prop) (Justified : N → Prop) : Prop :=
  ∀ n, Justified n → passesT allows means n

/-- (d): publicity for the proposers in `Q`. -/
def PublicityQ (allows : N → U → Prop) (proposing : N → P → U → Prop) (Justified : N → Prop) (Q : P → Prop) :
    Prop :=
  ∀ n, Justified n → ∀ p, Q p → permitsAct allows n (proposing n p)

/-- (c) does not give (a): proposing may use what the rule forbids beyond the proposer's means. -/
theorem means_not_advocacy :
    MeansPublic (fun (_ : Unit) (u : Bool) => u = true) (fun (_ : Unit) u => u = true) (fun _ => True) ∧
      ¬ Publicity (fun (_ : Unit) (u : Bool) => u = true) (fun _ (_ : Unit) _ => True) (fun _ => True) :=
  ⟨fun _ _ _ _ hu => hu, fun h => by simpa using h () trivial () false trivial⟩

/-- (d) with use gives the test for the proposers in `Q`. -/
theorem bridge_Q (allows : N → U → Prop) (means : P → U → Prop) (proposing : N → P → U → Prop)
    (use : ∀ n p u, means p u → proposing n p u) (Justified : N → Prop) (Q : P → Prop)
    (pub : PublicityQ allows proposing Justified Q) : ∀ n, Justified n → passesQ allows means Q n :=
  fun n j p q => closure allows n _ _ (use n p) (pub n j p q)

/-- (c) is exactly what a refutation needs: under it, a rule that fails the test is unjustified. -/
theorem means_refutes (allows : N → U → Prop) (means : P → U → Prop) (Justified : N → Prop)
    (mp : MeansPublic allows means Justified) (n : N) (fails : ¬ passesT allows means n) : ¬ Justified n :=
  fun j => fails (mp n j)

/-- The challenge premise is not derived from the facts: a rule that is challenged, counted justified and
permits no proposal of itself is consistent with every fact about the test, use and closure. -/
theorem challenge_premise_needed :
    ¬ ChallengeAccepts (fun (_ : Unit) (_ : Bool) => False) (fun _ p u => u = p) (fun _ => True)
      (fun _ => True) :=
  fun acc => by obtain ⟨p, hp⟩ := acc () trivial trivial; exact hp p rfl

/-- The global sceptic asks "why argue at all?", which challenges every rule. Its challenge then accepts
exactly argumentative justification, Stayton's P1, for every rule. -/
theorem global_challenge_iff (allows : N → U → Prop) (proposing : N → P → U → Prop) (Justified : N → Prop) :
    ChallengeAccepts allows proposing Justified (fun _ => True) ↔ Argumentative allows proposing Justified :=
  ⟨fun acc n j => acc n trivial j, fun arg n _ j => arg n j⟩

end Publicity

/-! ## Refutation, a family (review 2026-12-17, item C)

"Performative contradiction" has several readings. Five relations between a rule and the proposals of it:
* **some** (the model's): the rule forbids some proposer's means (`¬ passesT`);
* **every**: it forbids some means of every proposer, the weakest;
* **self**: it forbids the means of one given proposer, the one actually arguing;
* **advocacy**: it forbids some use some proposal of it makes;
* **logical**: "the rule is justified" is inconsistent with publicity (a set of sentences with no model).

How they relate (`every_gives_some`, `self_gives_some`, `some_gives_advocacy`, `some_iff_logical`): every
and self imply some; some implies advocacy given use; and some *is* logical inconsistency, given that a
proposal uses exactly its proposer's means. So the performative reading and the logical one coincide in the
model, and the others bracket them.

Which results survive every reading: a rule that forbids every proposer's means (slavery for all, "nobody
may use anything") is refuted under all five (`forbid_all_refuted_every_way`). A rule that privileges one
robot is refuted under some, advocacy, logical and the other robot's self, but not under every, nor when
only the privileged robot argues (`privileged_split`). So results against a privilege (impartiality, #23;
"a privileged robot's word", #2) rest on reading refutation over *every possible* proposer, as publicity's
universality reads it (`publicity_iff`), not on the actual arguer alone. -/

section Refutation

variable {N P U : Type}

def RefSome (allows : N → U → Prop) (means : P → U → Prop) (n : N) : Prop := ¬ passesT allows means n
def RefEvery (allows : N → U → Prop) (means : P → U → Prop) (n : N) : Prop :=
  ∀ p, ¬ permitsAct allows n (means p)
def RefSelf (allows : N → U → Prop) (means : P → U → Prop) (q : P) (n : N) : Prop :=
  ¬ permitsAct allows n (means q)
def RefAdvocacy (allows : N → U → Prop) (proposing : N → P → U → Prop) (n : N) : Prop :=
  ∃ p, ¬ permitsAct allows n (proposing n p)
def RefLogical (allows : N → U → Prop) (proposing : N → P → U → Prop) (n : N) : Prop :=
  ∀ Justified : N → Prop, Publicity allows proposing Justified → ¬ Justified n

theorem every_gives_some (allows : N → U → Prop) (means : P → U → Prop) (n : N) (q : P)
    (h : RefEvery allows means n) : RefSome allows means n :=
  fun t => h q (t q)

theorem self_gives_some (allows : N → U → Prop) (means : P → U → Prop) (q : P) (n : N)
    (h : RefSelf allows means q n) : RefSome allows means n :=
  fun t => h (t q)

theorem some_gives_advocacy (allows : N → U → Prop) (means : P → U → Prop) (proposing : N → P → U → Prop)
    (use : ∀ n p u, means p u → proposing n p u) (n : N) (h : RefSome allows means n) :
    RefAdvocacy allows proposing n :=
  fails_forbids_advocacy allows means proposing use n h

/-- The performative reading is the logical one: given that a proposal uses exactly its proposer's means,
a rule fails the test if and only if "it is justified" has no model together with publicity. -/
theorem some_iff_logical (allows : N → U → Prop) (means : P → U → Prop) (proposing : N → P → U → Prop)
    (use : ∀ n p u, means p u → proposing n p u) (exact : ∀ n p u, proposing n p u → means p u) (n : N) :
    RefSome allows means n ↔ RefLogical allows proposing n := by
  constructor
  · intro h J pub j
    exact h (bridge_of_publicity allows means proposing use J pub n j)
  · intro h t
    refine h (fun m => m = n) ?_ rfl
    intro m hm p u hu
    subst hm
    exact t p u (exact m p u hu)

/-- Advocacy is strictly broader: a rule that permits every proposer's means but forbids a further use a
proposal makes (a megaphone) is refuted as advocacy and not as some. -/
theorem advocacy_broader :
    RefAdvocacy (fun (_ : Unit) (u : Bool) => u = false) (fun _ (_ : Unit) _ => True) () ∧
    ¬ RefSome (fun (_ : Unit) (u : Bool) => u = false) (fun (_ : Unit) u => u = false) () :=
  ⟨⟨(), fun h => nomatch (h true trivial)⟩, fun h => h (fun _ _ hu => hu)⟩

/-- A rule forbidding every use is refuted under all five readings, wherever each proposer has some means
and the proposal uses them. -/
theorem forbid_all_refuted_every_way (means : P → U → Prop) (proposing : N → P → U → Prop)
    (use : ∀ n p u, means p u → proposing n p u) (has : ∀ p, ∃ u, means p u) (q : P) (n : N) :
    RefSome (fun (_ : N) (_ : U) => False) means n ∧ RefEvery (fun (_ : N) (_ : U) => False) means n ∧
      RefSelf (fun (_ : N) (_ : U) => False) means q n ∧
      RefAdvocacy (fun (_ : N) (_ : U) => False) proposing n ∧
      RefLogical (fun (_ : N) (_ : U) => False) proposing n := by
  have every : RefEvery (fun (_ : N) (_ : U) => False) means n := fun p t =>
    let ⟨u, hu⟩ := has p; t u hu
  have some := every_gives_some _ _ n q every
  refine ⟨some, every, every q, some_gives_advocacy _ _ _ use n some, ?_⟩
  intro J pub j
  exact some (bridge_of_publicity _ means proposing use J pub n j)

/-- A rule privileging robot `true` (only its body may be used), with two robots, each arguing with its own
body: refuted under some, advocacy and logical, and under self for robot `false`; not under every, and not
under self when only the privileged robot argues. -/
theorem privileged_split :
    let allows : Unit → Bool → Prop := fun _ u => u = true
    let means : Bool → Bool → Prop := fun p u => u = p
    let proposing : Unit → Bool → Bool → Prop := fun _ p u => u = p
    RefSome allows means () ∧ RefAdvocacy allows proposing () ∧ RefLogical allows proposing () ∧
      RefSelf allows means false () ∧ ¬ RefEvery allows means () ∧ ¬ RefSelf allows means true () := by
  intro allows means proposing
  have some : RefSome allows means () := fun t => nomatch (t false false rfl)
  refine ⟨some, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨false, fun t => nomatch (t false rfl)⟩
  · exact (some_iff_logical allows means proposing (fun _ _ _ h => h) (fun _ _ _ h => h) ()).1 some
  · exact fun t => nomatch (t false rfl)
  · intro h; exact h true (fun u hu => hu)
  · intro h; exact h (fun u hu => hu)

end Refutation

/-- Unchallenged, a rule that permits no proposal may be counted justified: universality holds vacuously,
no challenge is made, and the rule fails the test. -/
theorem unchallenged_not_enough :
    ChallengeAccepts (fun (_ : Unit) (_ : Bool) => False) (fun _ p u => u = p) (fun _ => True) (fun _ => False) ∧
      Universal (fun (_ : Unit) (_ : Bool) => False) (fun _ p u => u = p) (fun _ => True) ∧
      ¬ passesT (fun (_ : Unit) (_ : Bool) => False) (fun p u => u = p) () :=
  ⟨fun _ c => c.elim, fun _ _ p _ hp => (hp p rfl).elim, fun h => h true true rfl⟩

/-- A privileged proposer: two proposers (`true`, `false`), each using its own means, and one rule that
permits only `true`'s. Counting the rule justified meets argumentative justification, and it fails the
test. -/
theorem argumentative_not_enough :
    Argumentative (fun (_ : Unit) (u : Bool) => u = true) (fun _ p u => u = p) (fun _ => True) ∧
      ¬ passesT (fun (_ : Unit) (u : Bool) => u = true) (fun p u => u = p) () :=
  ⟨fun _ _ => ⟨true, fun _ h => h⟩, fun h => by simpa using h false false rfl⟩

/-- Silence: a rule that permits no proposal at all. Counting it justified meets universality, vacuously,
and it fails the test. -/
theorem universal_not_enough :
    Universal (fun (_ : Unit) (_ : Bool) => False) (fun _ p u => u = p) (fun _ => True) ∧
      ¬ passesT (fun (_ : Unit) (_ : Bool) => False) (fun p u => u = p) () :=
  ⟨fun _ _ p _ hp => (hp p rfl).elim, fun h => h true true rfl⟩

/-! ## The self-application test is the bridge's test

The bridge is stated over abstract rules, proposals and uses (`passesT`); the results use the concrete test
over histories (`AE.SelfApplication`). They are one test. Take the rules to be standards, a proposal to be
a history, a point of it and the robot that first held the good, at a point it hasn't let go, and its means
there the use of the good at that point. Read "a standard permits a robot's use at a point" as "guarantees"
it: the robot's dialogue is in force there and no other robot's is. Then a standard passes the bridge's test
exactly when it passes the self-application test (`selfApplication_iff_passesT`), and publicity, with use
and closure, gives the self-application test of every justified standard (`selfApplication_of_publicity`).

What this makes explicit is where two premises sit: exclusivity (R2) is the reading of "permits" as
"guarantees", and the test's scope, the first holder of each history, is the set of proposals; fresh start
carries it to later holders (`free_scope_too_weak` shows why the scope can't be read off holdings). -/

section ConcreteTest

variable {R : Type}

/-- A proposal: a history, a point of it, and the robot that first held the good, which hasn't let go by
the point. -/
structure Proposal (R : Type) where
  q : AE.Hist R
  k : Nat
  x : R
  first : AE.holder (q.drop (q.length - 1)) = some x
  inside : k < q.length
  inForce : ¬ AE.lets x (q.drop k) (q.length - 1 - k)

/-- A use: a robot's use of the good at a point of a history. -/
abbrev Use (R : Type) := AE.Hist R × Nat × R

/-- A standard guarantees a use if the robot's counted dialogue is in force there and no other robot's is. -/
def guarantees (sel : AE.Hist R → Nat → Prop) (u : Use R) : Prop :=
  ∀ y, AE.coversAt u.1 (sel u.1) u.2.1 y ↔ y = u.2.2

/-- A proposal uses its robot's good at its point. -/
def proposalMeans (p : Proposal R) (u : Use R) : Prop := u = (p.q, p.k, p.x)

theorem selfApplication_iff_passesT (sel : AE.Hist R → Nat → Prop) :
    AE.SelfApplication sel ↔ passesT guarantees (proposalMeans (R := R)) sel := by
  constructor
  · intro h p u hu
    subst hu
    exact h p.q p.x p.first p.k p.inside p.inForce
  · intro h q x hx k hk nl
    exact h ⟨q, k, x, hx, hk, nl⟩ (q, k, x) rfl

/-- **The test from publicity.** If a justified standard permits (guarantees) every proposal of it, with all
that proposing uses, and proposing uses the proposer's good at its point, every justified standard passes
the self-application test. -/
theorem selfApplication_of_publicity (proposing : (AE.Hist R → Nat → Prop) → Proposal R → Use R → Prop)
    (use : ∀ sel p u, proposalMeans p u → proposing sel p u) (Justified : (AE.Hist R → Nat → Prop) → Prop)
    (pub : Publicity guarantees proposing Justified) (sel : AE.Hist R → Nat → Prop) (j : Justified sel) :
    AE.SelfApplication sel :=
  (selfApplication_iff_passesT sel).2 (bridge_of_publicity guarantees proposalMeans proposing use Justified pub sel j)

end ConcreteTest

/-! ## Outcomes beyond a single verdict (justification §6)

A norm of the core gives one verdict per resource and history, so a right split by kind of use, a duty to
act and a claim against a person can't be stated in it. `Outcome` is a richer language: a verdict for each
use of a resource *by kind* (a use is any `U`, which may pair a resource with a kind of use), a set of
duties (acts owed) and a set of claims, each a separate part of what a rule says. The test is restated over
it unchanged: at every proposal, the rule permits the proposer's means (`passesO`).

What the restated test fixes, and what it leaves:
* it reads only the verdicts on uses arguing makes: two outcomes that agree there pass alike, whatever their
  other verdicts, duties and claims (`passesO_congr`). So a right split by kind of use passes exactly when
  it permits each kind arguing makes (Ashbach's bundles: the test fixes one stick of each bundle, not the
  bundle), and a duty or a claim is invisible to it (`duties_invisible`);
* a duty reaches the test only through its enforcement, a permission to use the bearer's means. A
  consistent rule (it never permits two uses that exclude each other) that permits an enforcement excluding
  a use some proposer's arguing makes fails the test (`enforcement_fails`), which is #6 in this language;
* the core's form is the special case of verdicts that don't depend on kind (`passesO_coarse`). -/

/-- What a rule says: a verdict for each use (resource and kind), the acts owed, and the claims held. -/
structure Outcome (N U D C : Type) where
  allows : N → U → Prop
  owes : N → D → Prop
  claims : N → C → Prop

section Outcomes

variable {N P U D C : Type}

/-- The test over outcomes: at every proposal, the rule permits each use the proposer's arguing makes. -/
def passesO (o : Outcome N U D C) (means : P → U → Prop) (n : N) : Prop := passesT o.allows means n

/-- The test reads only the verdicts on uses arguing makes. -/
theorem passesO_congr (o o' : Outcome N U D C) (means : P → U → Prop) (n : N)
    (agree : ∀ p u, means p u → (o.allows n u ↔ o'.allows n u)) : passesO o means n ↔ passesO o' means n :=
  ⟨fun h p u m => (agree p u m).1 (h p u m), fun h p u m => (agree p u m).2 (h p u m)⟩

/-- Duties and claims, as such, are invisible to the test: two outcomes with the same verdicts pass alike. -/
theorem duties_invisible (o : Outcome N U D C) (owes : N → D → Prop) (claims : N → C → Prop)
    (means : P → U → Prop) (n : N) : passesO { o with owes, claims } means n ↔ passesO o means n :=
  Iff.rfl

/-- A rule is consistent if it never permits two uses that exclude each other. -/
def Consistent (o : Outcome N U D C) (excl : U → U → Prop) (n : N) : Prop :=
  ∀ u v, o.allows n u → o.allows n v → ¬ excl u v

/-- **A duty enforced on a proposer's means fails the test**: a consistent rule that permits an enforcement
`e` excluding a use some proposer's arguing makes doesn't permit that use. -/
theorem enforcement_fails (o : Outcome N U D C) (excl : U → U → Prop) (means : P → U → Prop) (n : N)
    (cons : Consistent o excl n) (e : U) (he : o.allows n e) (p : P) (u : U) (hu : means p u)
    (hx : excl e u) : ¬ passesO o means n :=
  fun h => cons e u he (h p u hu) hx

/-- The core's form: a verdict per resource, the same for every kind of use. Over such rules, the test over
kinded uses is the test over resources. -/
theorem passesO_coarse {R K : Type} [Nonempty K] (o : Outcome N (R × K) D C) (v : N → R → Prop)
    (coarse : ∀ n r k, o.allows n (r, k) ↔ v n r) (means : P → R → Prop) (n : N) :
    passesO o (fun p (u : R × K) => means p u.1) n ↔ passesT v means n := by
  constructor
  · intro h p r m
    exact (coarse n r Classical.ofNonempty).1 (h p (r, Classical.ofNonempty) m)
  · intro h p u m
    exact (coarse n u.1 u.2).2 (h p u.1 m)

/-- A split right: arguing reads a resource and never burns it. A rule that permits reading and forbids
burning passes; one that forbids reading fails, whatever it says of burning. -/
theorem split_right :
    passesO (⟨fun (_ : Unit) (k : Bool) => k = true, fun _ (_ : Unit) => True, fun _ (_ : Unit) => True⟩ :
        Outcome Unit Bool Unit Unit) (fun (_ : Unit) k => k = true) () ∧
      ¬ passesO (⟨fun (_ : Unit) (k : Bool) => k = false, fun _ (_ : Unit) => False, fun _ (_ : Unit) => False⟩ :
        Outcome Unit Bool Unit Unit) (fun (_ : Unit) k => k = true) () :=
  ⟨fun _ _ h => h, fun h => by simpa using h () true rfl⟩

end Outcomes

/-! ## Directed duties (Hohfeld; review 2026-12-17, item 4)

`Outcome` holds duties as an undirected set, so the test can only reach them through enforcement. Here a
duty is directed, as Hohfeld's correlatives have it: a bearer owes a claimant an act at a time, and the
claimant's claim is the same fact seen from the other side (`claim_correlative`). Performing an act uses
some of the bearer's means (`perf`). A rule *honours* its duties if it permits every use their performance
makes, which is deontic logic's "ought implies may"; it is *consistent* if it never permits two uses that
exclude each other. No enforcement enters. Then:
* **a duty that crowds out arguing is refuted, unenforced**: if performing it excludes a use some
  proposer's arguing makes, an honouring, consistent rule fails the test (`crowding_out_refuted`). A duty of
  service at every moment, or one owed exactly when the bearer would argue, is of this kind;
* **a duty compatible with arguing passes**: where no performance excludes an arguing use, the rule that
  permits both passes, honours the duty and is consistent (`compatible_duty_passes`); rescue at a moment the
  rescuer isn't arguing is the example (`duty_by_slot`). So positive duties are not refuted as such: their
  status is open, as for #6's unenforced duty, and only enforcement on the bearer's means, or performance
  that crowds out arguing, is refuted;
* **the claimant doesn't matter to the test**: honouring depends only on who owes what when, never on
  to whom (`claimant_irrelevant`). Directedness is real content (who may waive, who may sue) that the test
  leaves to convention;
* **a claimant's waiver removes the duty** (`waiver_removes`), Hohfeld's power: a refuted duty, once
  waived, constrains nothing.

This answers the review's question in the model's terms: a positive duty is incompatible with the means
of arguing exactly when its performance excludes a use arguing makes, and otherwise is neither refuted
nor required by the test. -/

section Directed

variable {P A T U : Type}

/-- A directed duty: `owes b c a t`, the bearer `b` owes the claimant `c` the act `a` at time `t`. -/
structure Directed (P A T : Type) where
  owes : P → P → A → T → Prop

/-- Hohfeld's correlative: the claimant's claim against the bearer. -/
def ClaimAgainst (d : Directed P A T) (c b : P) (a : A) (t : T) : Prop := d.owes b c a t

theorem claim_correlative (d : Directed P A T) (c b : P) (a : A) (t : T) :
    ClaimAgainst d c b a t ↔ d.owes b c a t := Iff.rfl

/-- A rule (its permitted uses) honours the duties if it permits every use their performance makes. -/
def Honours (allows : U → Prop) (perf : P → A → T → U → Prop) (d : Directed P A T) : Prop :=
  ∀ b c a t, d.owes b c a t → ∀ u, perf b a t u → allows u

def ConsistentU (allows : U → Prop) (excl : U → U → Prop) : Prop :=
  ∀ u v, allows u → allows v → ¬ excl u v

def PassesU (allows : U → Prop) (means : P → U → Prop) : Prop := ∀ p u, means p u → allows u

theorem crowding_out_refuted (allows : U → Prop) (perf : P → A → T → U → Prop) (d : Directed P A T)
    (excl : U → U → Prop) (means : P → U → Prop) (hon : Honours allows perf d) (cons : ConsistentU allows excl)
    (b c : P) (a : A) (t : T) (owed : d.owes b c a t) (e : U) (pe : perf b a t e) (q : P) (u : U)
    (mu : means q u) (x : excl e u) : ¬ PassesU allows means :=
  fun h => cons e u (hon b c a t owed e pe) (h q u mu) x

theorem compatible_duty_passes (perf : P → A → T → U → Prop) (d : Directed P A T) (excl : U → U → Prop)
    (means : P → U → Prop)
    (compat : ∀ u v,
      ((∃ p, means p u) ∨ ∃ b c a t, d.owes b c a t ∧ perf b a t u) →
      ((∃ p, means p v) ∨ ∃ b c a t, d.owes b c a t ∧ perf b a t v) → ¬ excl u v) :
    let allows : U → Prop := fun u => (∃ p, means p u) ∨ ∃ b c a t, d.owes b c a t ∧ perf b a t u
    PassesU allows means ∧ Honours allows perf d ∧ ConsistentU allows excl :=
  ⟨fun p _ m => .inl ⟨p, m⟩, fun b c a t o _ pu => .inr ⟨b, c, a, t, o, pu⟩, compat⟩

/-- Honouring reads only who owes what when, never to whom. -/
theorem claimant_irrelevant (allows : U → Prop) (perf : P → A → T → U → Prop) (d : Directed P A T) :
    Honours allows perf d ↔ ∀ b a t, (∃ c, d.owes b c a t) → ∀ u, perf b a t u → allows u :=
  ⟨fun h b a t ⟨c, o⟩ => h b c a t o, fun h b c a t o => h b a t ⟨c, o⟩⟩

/-- The claimant's waiver of one duty. -/
def waive (d : Directed P A T) (b0 c0 : P) (a0 : A) (t0 : T) : Directed P A T :=
  ⟨fun b c a t => d.owes b c a t ∧ ¬ (b = b0 ∧ c = c0 ∧ a = a0 ∧ t = t0)⟩

theorem waiver_removes (d : Directed P A T) (b c : P) (a : A) (t : T) : ¬ (waive d b c a t).owes b c a t :=
  fun h => h.2 ⟨rfl, rfl, rfl, rfl⟩

/-- An example by time slot: a use is (slot, whether it performs the duty); two uses in one slot with
different activities exclude each other. The bearer argues in slot `false`. A duty performed in slot `true`
passes; one performed in slot `false` crowds out arguing and is refuted, with no enforcement. -/
theorem duty_by_slot :
    let excl : Bool × Bool → Bool × Bool → Prop := fun u v => u.1 = v.1 ∧ u.2 ≠ v.2
    let means : Unit → Bool × Bool → Prop := fun _ u => u = (false, false)
    let d : Directed Unit Unit Unit := ⟨fun _ _ _ _ => True⟩
    (PassesU (fun u => u = (false, false) ∨ u = (true, true)) means ∧
      Honours (fun u => u = (false, false) ∨ u = (true, true)) (fun _ _ _ u => u = (true, true)) d ∧
      ConsistentU (fun u => u = (false, false) ∨ u = (true, true)) excl) ∧
    (∀ allows : Bool × Bool → Prop, Honours allows (fun _ _ _ u => u = (false, true)) d →
      ConsistentU allows excl → ¬ PassesU allows means) := by
  intro excl means d
  refine ⟨⟨fun _ _ m => .inl m, fun _ _ _ _ _ _ pu => .inr pu, ?_⟩, ?_⟩
  · rintro u v (rfl | rfl) (rfl | rfl) ⟨h1, h2⟩ <;> simp_all
  · intro allows hon cons
    exact crowding_out_refuted allows _ d excl means hon cons () () () () trivial (false, true) rfl ()
      (false, false) rfl ⟨rfl, by decide⟩

end Directed

/-! ## Russell's barrier, for this model

Russell (2022, Theorem 2, p. 614; the Limited Normative Barrier, p. 626): a sentence is normative if its
truth can change when only the norms change (an *S-shift*: the same worlds, other ideal ones). Premises that
survive every such shift entail a normative conclusion only if every shift of every model of the premises
satisfies it, the *unless* clause. Here a model holds the facts about rules (which rules pass the test) and
an assignment of which are justified; a shift changes the assignment only. -/

structure Model (N : Type) where
  passes : N → Prop
  just : N → Prop

/-- `M'` is a shift of `M`: the same facts, possibly other norms. -/
def Shift {N : Type} (M M' : Model N) : Prop := M'.passes = M.passes

/-- The barrier: from premises about the facts alone, "rule `n` is unjustified" never follows, because a
shift that counts `n` justified keeps every premise true. -/
theorem barrier {N : Type} (Γ : Model N → Prop) (hΓ : ∀ M M', Shift M M' → Γ M → Γ M') (n : N)
    (M : Model N) (hM : Γ M) : ¬ (∀ M, Γ M → ¬ M.just n) := by
  intro h
  let M' : Model N := ⟨M.passes, fun _ => True⟩
  exact h M' (hΓ M M' rfl hM) trivial

/-- The unless clause, met as "ought implies can" meets it (Russell §5.5, p. 627): if the logic admits only models
whose justified rules pass the test (the bridge, read as a constraint on admissible norms, as DML's ideal
worlds are a subset of the possible ones), then "fails the test" entails "unjustified" in every admissible
model, and in every admissible shift. -/
theorem unless_met {N : Type} (n : N) (M : Model N) (adm : ∀ m, M.just m → M.passes m)
    (fails : ¬ M.passes n) : ¬ M.just n :=
  fun j => fails (adm n j)

end AE.Form

/-!
# A dominant aggressor (result #46, `ae variation dominance`, kernel.md §9.13)

Strength is abstract here: `t` is the defenders' joint strength, `d` the aggressor's. A successful taking
moves one unit of strength from the defenders to the aggressor; a failed one moves nothing. The engine's
enumeration covers 2–4 units; these theorems hold for any strengths, any number of takings and any delay.
-/
namespace AE.Dominance

/-- The defenders' joint strength and the aggressor's, after a sequence of attempts (`true`: it took). -/
def run : List Bool → Int × Int → Int × Int
  | [], s => s
  | b :: bs, (t, d) => run bs (if b then (t - 1, d + 1) else (t, d))

/-- Each taking moves the margin by two: the aggressor gains what the defenders lose. -/
theorem run_margin (bs : List Bool) (s : Int × Int) :
    (run bs s).1 - (run bs s).2 = s.1 - s.2 - 2 * bs.count true := by
  induction bs generalizing s with
  | nil => simp [run]
  | cons b bs ih =>
    obtain ⟨t, d⟩ := s
    cases b <;> simp [run, ih] <;> omega

/-- The coalition stops the aggressor (is at least as strong) exactly when it started two ahead per taking. -/
theorem stopped_iff (bs : List Bool) (s : Int × Int) :
    (run bs s).2 ≤ (run bs s).1 ↔ s.2 + 2 * bs.count true ≤ s.1 := by
  have := run_margin bs s; omega

/-- Answered by all after at most `k` attempts (`k` = the delay plus one), the aggressor is stopped whatever
it attempts, if the coalition starts `2k` ahead. -/
theorem held (k : Nat) (bs : List Bool) (hk : bs.length ≤ k) (s : Int × Int) (h : s.2 + 2 * k ≤ s.1) :
    (run bs s).2 ≤ (run bs s).1 := by
  have hc : bs.count true ≤ bs.length := List.count_le_length
  rw [stopped_iff]; omega

/-- And not otherwise: if the coalition starts less than `2k` ahead, `k` successful takings leave the
aggressor stronger than all of them, so nothing can stop it. Each round of delay costs two more. -/
theorem dominant (k : Nat) (s : Int × Int) (h : s.1 < s.2 + 2 * k) :
    (run (List.replicate k true) s).1 < (run (List.replicate k true) s).2 := by
  have := run_margin (List.replicate k true) s
  simp at this; omega

/-- Answered at once (`k = 1`): the threshold is two. -/
theorem at_once (s : Int × Int) :
    (∀ b, (run [b] s).2 ≤ (run [b] s).1) ↔ s.2 + 2 ≤ s.1 := by
  constructor
  · intro h; have := (stopped_iff [true] s).1 (h true); simpa using this
  · intro h b; exact held 1 [b] (by simp) s (by omega)

/-- Defence by the victim only: with strength `v`, a taking succeeds when the aggressor is stronger
(`v < d`), and the victim alone stops the aggressor afterwards exactly when the taking failed. So the victim
alone can answer only attempts that fail, and an aggressor stronger than any one unit picks them off. -/
theorem victim_alone (v d : Int) :
    (let a := if v < d then (v - 1, d + 1) else (v, d); a.2 ≤ a.1) ↔ ¬ v < d := by
  by_cases h : v < d <;> simp [h] <;> omega

/-- The kernel's gate (`engine.rs`, `strong_enough`): with `n` the strength a D starts with (`--strength`,
0 off), `e` enforcers of strength 2 each and `k` takings so far (each moving 1 from the defenders to the D),
force against the D goes ahead when `2e - k ≥ n + k`. -/
def strongEnough (n e k : Nat) : Bool := n == 0 || decide ((n : Int) + k ≤ 2 * (e : Int) - k)

/-- The gate is exactly `run`'s "stopped": the enforcers, having lost `k` takings, are at least as strong as
the D that made them. So the engine's check is the model of this namespace, not a separate rule. -/
theorem strongEnough_iff (n e k : Nat) (hn : n ≠ 0) :
    strongEnough n e k = true ↔
      (run (List.replicate k true) (2 * (e : Int), n)).2 ≤ (run (List.replicate k true) (2 * (e : Int), n)).1 := by
  rw [stopped_iff]
  simp [strongEnough, hn]
  omega

/-- Answered after one taking, the engine's D is stopped iff it starts at most two below the enforcers'
joint strength: the cut measured in the kernel (2F: D=2 stopped, D=3 not; 3F: D=4 stopped, D=5 not). -/
theorem strongEnough_cut (n e : Nat) (hn : n ≠ 0) :
    strongEnough n e 1 = true ↔ n + 2 ≤ 2 * e := by
  simp [strongEnough, hn]
  omega

example : strongEnough 2 2 1 = true ∧ strongEnough 3 2 1 = false ∧
    strongEnough 4 3 1 = true ∧ strongEnough 5 3 1 = false := by decide

end AE.Dominance

/-!
# Revision of findings (result #45, `evidence.rs`, `World::revise`)

A stopper proves a reason by its own sight, or by enough testimony from units not excluded. Revision
excludes the testimony of every unit currently stopped, and undoes a stop whose stopper can then no longer
prove its reason. Undoing stops only restores units, so the excluded set only shrinks as revision goes on.
-/
namespace AE.Revision

/-- Proof of a reason: sight, or at least `need` witnesses among those not excluded. -/
def proves (saw : Bool) (need : Nat) (ws : List Nat) (ex : Nat → Bool) : Prop :=
  saw = true ∨ need ≤ (ws.filter (fun w => !ex w)).length

theorem filter_mono (ws : List Nat) (p q : Nat → Bool) (h : ∀ w, p w = true → q w = true) :
    (ws.filter p).length ≤ (ws.filter q).length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    by_cases hp : p w = true
    · have hq := h w hp; simp [hp, hq]; omega
    · by_cases hq : q w = true
      · simp [hp, hq]; omega
      · simp [hp, hq]; omega

/-- What a unit saw proves it whatever testimony is excluded: revision never undoes a stop made on sight. -/
theorem sight_kept (need : Nat) (ws : List Nat) (ex : Nat → Bool) : proves true need ws ex :=
  Or.inl rfl

/-- Excluding fewer witnesses never loses proof. -/
theorem proves_antitone (saw : Bool) (need : Nat) (ws : List Nat) (ex ex' : Nat → Bool)
    (h : ∀ u, ex' u = true → ex u = true) : proves saw need ws ex → proves saw need ws ex' := by
  rintro (hs | hn)
  · exact Or.inl hs
  · refine Or.inr (Nat.le_trans hn (filter_mono ws _ _ ?_))
    intro w hw; cases hx : ex' w <;> simp_all

/-- Revision frees no aggressor proven at its start: if the reason is proven with the testimony of every unit
stopped at the start excluded, it stays proven at every later step, since the excluded set only shrinks. -/
theorem never_undone (saw : Bool) (need : Nat) (ws : List Nat) (ex : Nat → Nat → Bool)
    (shrinks : ∀ k u, ex k u = true → ex 0 u = true) (h0 : proves saw need ws (ex 0)) :
    ∀ k, proves saw need ws (ex k) :=
  fun k => proves_antitone saw need ws (ex 0) (ex k) (shrinks k) h0

/-- And what revision can undo: a stop proven only by the testimony of units that are themselves stopped. -/
theorem undone_only_on_testimony (saw : Bool) (need : Nat) (ws : List Nat) (ex : Nat → Bool)
    (h : ¬ proves saw need ws ex) : saw = false ∧ (ws.filter (fun w => !ex w)).length < need := by
  unfold proves at h; cases saw <;> simp_all

/-- Colluders (#49): a false reason is seen by no one, and testified to only by colluders. With fewer
distinct colluders than the rule needs, it is never proven, whatever is excluded, so no innocent is stopped
on it and there is nothing for revision to undo. -/
theorem colluders_short (need : Nat) (ws cs : List Nat) (ex : Nat → Bool) (hn : ws.Nodup)
    (hc : ∀ w ∈ ws, w ∈ cs) (hk : cs.length < need) : ¬ proves false need ws ex := by
  rintro (h | h)
  · cases h
  · have h1 := List.length_filter_le (fun w => !ex w) ws
    have h2 := List.Nodup.length_le_of_subset hn hc
    omega

/-- And with as many as it needs, while none of them is stopped, they prove it: the rule of proof must come
first, and revision undoes such a stop only once a colluder is itself stopped (`undone_only_on_testimony`). -/
theorem colluders_enough (need : Nat) (cs : List Nat) (hk : need ≤ cs.length) :
    proves false need cs (fun _ => false) := by
  right; have : cs.filter (fun w => !(fun _ => false) w) = cs := List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [this]; exact hk

end AE.Revision

/-!
# Mixed conventions (result #51, `ae variation mixed`, kernel.md §9.14)

Robots that read one question differently share the facts and classify them differently. `a k x` says
whether reading `k` counts unit `x` as an aggressor not yet answered. Each reading applies the kernel's rule
to the same acts: force against an unanswered aggressor answers it, and force against anyone else makes
its user an aggressor. These theorems hold for any number of robots and two readings, any targets, and every
round.
-/
namespace AE.Mixed

/-- Who each reading counts as an unanswered aggressor. -/
abbrev Agg := Bool → Nat → Bool

/-- One round. `us`: the robots; `ts`: every unit that can be a target; `tg u t`: robot `u` uses force
against `t`. -/
def step (us ts : List Nat) (tg : Nat → Nat → Bool) (a : Agg) : Agg := fun k x =>
  (a k x && !(us.any fun u => tg u x)) || (us.contains x && ts.any fun t => tg x t && !a k t)

/-- Rounds under a policy: `pol a` is the force each robot uses in a state `a`. -/
def run (us ts : List Nat) (pol : Agg → Nat → Nat → Bool) : Nat → Agg → Agg
  | 0, a => a
  | n + 1, a => run us ts pol n (step us ts (pol a) a)

/-- Force on common ground (only against units every reading present counts as unanswered aggressors)
makes no one an aggressor under any of those readings. -/
theorem common_step (us ts : List Nat) (tg : Nat → Nat → Bool) (a : Agg) (ks : List Bool)
    (hc : ∀ u t, tg u t = true → ∀ k ∈ ks, a k t = true) :
    ∀ k ∈ ks, ∀ x, step us ts tg a k x = true → a k x = true := by
  intro k hk x h
  simp only [step, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with ⟨h1, _⟩ | ⟨_, t, _, h2, h3⟩
  · exact h1
  · have := hc x t h2 k hk; simp_all

/-- So at every round of a policy that keeps to common ground, each reading's aggressors are among those it
counted at the start: no force is ever an aggression under any reading present, and no feud begins. -/
theorem common_never_grows (us ts : List Nat) (pol : Agg → Nat → Nat → Bool) (ks : List Bool)
    (hc : ∀ a u t, pol a u t = true → ∀ k ∈ ks, a k t = true) :
    ∀ n a, ∀ k ∈ ks, ∀ x, run us ts pol n a k x = true → a k x = true := by
  intro n
  induction n with
  | zero => intro a k _ x h; exact h
  | succ n ih =>
    intro a k hk x h
    exact common_step us ts (pol a) a ks (hc a) k hk x (ih _ k hk x h)

/-- Each robot on its own reading: a robot that acts uses force against every other unit its reading counts
as an unanswered aggressor. -/
def own (rd : Nat → Bool) (acts : Nat → Bool) (a : Agg) (u t : Nat) : Bool :=
  acts u && (t != u) && a (rd u) t

/-- On its own reading no robot ever becomes an aggressor: it uses force only against aggressors. -/
theorem own_innocent (us ts : List Nat) (rd acts : Nat → Bool) (a : Agg)
    (hi : ∀ u ∈ us, a (rd u) u = false) : ∀ u ∈ us, step us ts (own rd acts a) a (rd u) u = false := by
  intro u hu
  have h0 := hi u hu
  simp only [step, own, h0, Bool.false_and, Bool.false_or, Bool.and_eq_false_imp]
  intro _
  simp only [List.any_eq_false]
  intro t _ h
  cases hb : a (rd u) t <;> simp [hb] at h

/-- A unit that one reading counts as an unanswered aggressor and the other doesn't. -/
def disputed (ts : List Nat) (a : Agg) : Prop := ∃ x ∈ ts, ∃ k, a k x = true ∧ a (!k) x = false

/-- Each side's answer is the other's aggression: when every robot acts on its own reading and both readings
are held, a disputed unit is answered by a robot of the reading that counts it, which the other reading then
counts as an aggressor. -/
theorem own_step (us ts : List Nat) (rd acts : Nat → Bool) (a : Agg)
    (hall : ∀ u, acts u = true) (both : ∀ k, ∃ u ∈ us, rd u = k)
    (hi : ∀ u ∈ us, a (rd u) u = false) (hd : disputed ts a) :
    ∃ u ∈ us, ∃ k, step us ts (own rd acts a) a k u = true ∧ step us ts (own rd acts a) a (!k) u = false := by
  obtain ⟨x, hx, k, hk, hnk⟩ := hd
  obtain ⟨u, hu, hru⟩ := both k
  have hne : x ≠ u := by
    intro e; subst e; have := hi x hu; rw [hru] at this; simp_all
  refine ⟨u, hu, !k, ?_, ?_⟩
  · simp only [step, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
    right
    refine ⟨List.contains_iff_mem.mpr hu, x, hx, ?_, ?_⟩
    · simp [own, hall, hru, hk, hne]
    · simp [hnk]
  · have := own_innocent us ts rd acts a hi u hu
    rw [hru] at this; simpa using this

/-- And so the feud never ends: while both readings are held and every robot acts, in every round some robot
is an aggressor under one reading and not the other, and is answered in the next. -/
theorem own_feud (us ts : List Nat) (rd acts : Nat → Bool) (hsub : ∀ u ∈ us, u ∈ ts)
    (hall : ∀ u, acts u = true) (both : ∀ k, ∃ u ∈ us, rd u = k) :
    ∀ n a, (∀ u ∈ us, a (rd u) u = false) → disputed ts a →
      disputed ts (run us ts (own rd acts) n a) := by
  intro n
  induction n with
  | zero => intro a _ hd; exact hd
  | succ n ih =>
    intro a hi hd
    apply ih
    · exact own_innocent us ts rd acts a hi
    · obtain ⟨u, hu, k, h1, h2⟩ := own_step us ts rd acts a hall both hi hd
      exact ⟨u, hsub u hu, k, h1, h2⟩

/-- The aggressor's risk (R15): force goes either where every reading counts the target, or against a unit in
`R`. Then every new aggressor under any reading used force against a unit in `R`. The theorem holds for any
`R`; reading `R` as the common aggressors (whose act every reading counted) is the intended instantiation,
assumed, not checked here. -/
theorem risk_step (us ts : List Nat) (tg : Nat → Nat → Bool) (a : Agg) (ks : List Bool) (R : Nat → Bool)
    (hc : ∀ u t, tg u t = true → (∀ k ∈ ks, a k t = true) ∨ R t = true) :
    ∀ k ∈ ks, ∀ x, step us ts tg a k x = true → a k x = true ∨ ∃ t, tg x t = true ∧ R t = true := by
  intro k hk x h
  simp only [step, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with ⟨h1, _⟩ | ⟨_, t, _, h2, h3⟩
  · exact Or.inl h1
  · rcases hc x t h2 with hall | hr
    · have := hall k hk; simp_all
    · exact Or.inr ⟨t, h2, hr⟩

/-- So at every round: a robot that any reading present counts as an aggressor was one at the start, or used
force against a unit of R at some point. R is arbitrary: that it is the set of common aggressors (the rogue)
is assumed when the theorem is applied, not proved here. -/
theorem risk_run (us ts : List Nat) (pol : Agg → Nat → Nat → Bool) (ks : List Bool) (R : Nat → Bool)
    (hc : ∀ a u t, pol a u t = true → (∀ k ∈ ks, a k t = true) ∨ R t = true) :
    ∀ n a, ∀ k ∈ ks, ∀ x, run us ts pol n a k x = true →
      a k x = true ∨ ∃ a' t, pol a' x t = true ∧ R t = true := by
  intro n
  induction n with
  | zero => intro a k _ x h; exact Or.inl h
  | succ n ih =>
    intro a k hk x h
    rcases ih _ k hk x h with h1 | h1
    · rcases risk_step us ts (pol a) a ks R (hc a) k hk x h1 with h2 | ⟨t, h2, h3⟩
      · exact Or.inl h2
      · exact Or.inr ⟨a, t, h2, h3⟩
    · exact Or.inr h1

/-- A covenant: the robots `sg` signed a contract choosing the reading `ag`, and every reading defers to it
for a signer. -/
def defer (sg : Nat → Bool) (ag : Bool) (a : Agg) : Agg := fun k x => if sg x then a ag x else a k x

/-- Rounds under a covenant: each round's counts, with every reading deferring to the agreed one for signers. -/
def runC (us ts : List Nat) (sg : Nat → Bool) (ag : Bool) (pol : Agg → Nat → Nat → Bool) : Nat → Agg → Agg
  | 0, a => a
  | n + 1, a => runC us ts sg ag pol n (defer sg ag (step us ts (pol a) a))

/-- Force on common ground, read with the covenant, makes no one an aggressor under any reading: signers are
judged by the reading they chose, everyone else as before (`common_never_grows`). -/
theorem covenant_never_grows (us ts : List Nat) (sg : Nat → Bool) (ag : Bool) (pol : Agg → Nat → Nat → Bool)
    (ks : List Bool) (hag : ag ∈ ks) (hc : ∀ a u t, pol a u t = true → ∀ k ∈ ks, a k t = true) :
    ∀ n a, (∀ k x, sg x = true → a k x = a ag x) →
      ∀ k ∈ ks, ∀ x, runC us ts sg ag pol n a k x = true → a k x = true := by
  intro n
  induction n with
  | zero => intro a _ k _ x h; exact h
  | succ n ih =>
    intro a hd k hk x h
    have hd1 : ∀ k x, sg x = true → defer sg ag (step us ts (pol a) a) k x = defer sg ag (step us ts (pol a) a) ag x := by
      intro k x hx; simp [defer, hx]
    have h1 := ih _ hd1 k hk x h
    have cs := common_step us ts (pol a) a ks (hc a)
    by_cases hx : sg x = true
    · simp only [defer, hx, ite_true] at h1
      rw [hd k x hx]; exact cs ag hag x h1
    · simp only [defer, hx] at h1
      exact cs k hk x (by simpa using h1)

/-- The owed claim's dilemma, part 1: under common ground, with a reading `s` that doesn't count the rogue `d`
(outside the robots) and a reading `w` that does (its victim's claim), no one ever answers `d`, so the claim
stands under `w` at every round. -/
theorem common_leaves_owed (us ts : List Nat) (pol : Agg → Nat → Nat → Bool) (ks : List Bool) (s w : Bool)
    (hs : s ∈ ks) (hc : ∀ a u t, pol a u t = true → ∀ k ∈ ks, a k t = true) (d : Nat) (hd : d ∉ us) :
    ∀ n a, a s d = false → a w d = true → run us ts pol n a w d = true := by
  intro n
  induction n with
  | zero => intro a _ hw; exact hw
  | succ n ih =>
    intro a hsd hw
    have none : ∀ u, pol a u d = false := by
      intro u; cases h : pol a u d
      · rfl
      · have := hc a u d h s hs; simp_all
    apply ih
    · simp [step, hsd]; intro h; exact absurd h hd
    · simp [step, hw, none]

/-- Part 2: answering `d` makes the answerer an aggressor under `s`. -/
theorem answer_wrongs_under_strict (us ts : List Nat) (tg : Nat → Nat → Bool) (a : Agg) (s : Bool) (u d : Nat)
    (hu : u ∈ us) (hd : d ∈ ts) (ht : tg u d = true) (hsd : a s d = false) : step us ts tg a s u = true := by
  simp only [step, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
  right
  exact ⟨List.contains_iff_mem.mpr hu, d, hd, ht, by simp [hsd]⟩

/-- So in any round, either no robot answers the rogue and its victim's claim stands under `w`, or a robot that
answered it is an aggressor under `s`: every resolution leaves a wrong under some reading, for any number of
robots. -/
theorem owed_dilemma (us ts : List Nat) (tg : Nat → Nat → Bool) (a : Agg) (s w : Bool) (d : Nat)
    (hd : d ∈ ts) (hsd : a s d = false) (hw : a w d = true) :
    step us ts tg a w d = true ∨ ∃ u ∈ us, tg u d = true ∧ step us ts tg a s u = true := by
  by_cases h : us.any (fun u => tg u d) = true
  · right
    obtain ⟨u, hu, ht⟩ := List.any_eq_true.mp h
    exact ⟨u, hu, ht, answer_wrongs_under_strict us ts tg a s u d hu hd ht hsd⟩
  · left
    simp only [Bool.not_eq_true] at h
    simp [step, hw, h]

end AE.Mixed

/-! ## Safety at every horizon from an inductive invariant (open question 014)

The engine is a step relation on a finite state. `safety_every_horizon` is the compositional step: an
invariant that holds initially, is kept by every step, and excludes failure gives safety at every horizon.
What open question 014 still needs is the engine's step formalised and an invariant for it; `ae reach
--fields` shows the norm set is the only part of the state that keeps growing, so the invariant is one
about norms (kernel.md §9.1). -/

namespace AE.Safety

/-- The states reachable in `n` steps from an initial one. -/
inductive ReachN {S : Type} (step : S → S → Prop) (init : S → Prop) : Nat → S → Prop
  | start (s : S) : init s → ReachN step init 0 s
  | next (n : Nat) (s t : S) : ReachN step init n s → step s t → ReachN step init (n + 1) t

theorem invariant_holds {S : Type} (step : S → S → Prop) (init I : S → Prop) (h0 : ∀ s, init s → I s)
    (hs : ∀ s t, I s → step s t → I t) : ∀ n s, ReachN step init n s → I s := by
  intro n s r
  induction r with
  | start s hi => exact h0 s hi
  | next n s t _ st ih => exact hs s t ih st

/-- **Safety at every horizon.** An inductive invariant that excludes failure keeps every reachable state
safe, at every number of rounds. -/
theorem safety_every_horizon {S : Type} (step : S → S → Prop) (init safe I : S → Prop)
    (h0 : ∀ s, init s → I s) (hs : ∀ s t, I s → step s t → I t) (hI : ∀ s, I s → safe s) :
    ∀ n s, ReachN step init n s → safe s :=
  fun n s r => hI s (invariant_holds step init I h0 hs n s r)

end AE.Safety

/-! ## Conflict-freedom and universality (Slenzok 2022, 2026; literature.md SL8)

Slenzok grounds property in two things arguing presupposes: norms that exclude conflict if everyone follows
them, and a community in which every arguer has the same rights. He leaves open whether only the libertarian
rules qualify. Here a law says, after any history of a good, who may hold it next. It isn't assumed to
name one robot, so that shared, forbidden and open goods are laws too.

* **Bodies.** With three robots or more, a universal rule that gives each body one decider, the same after every
  history, is self-ownership (`body_unique`). With two, "each decides for the other" is universal as well
  (`crossed_universal`).
* **Goods.** Not unique: `nobody` (no one may ever hold it) and `oneRound` (whoever holds it must leave it
  after a round) are universal and conflict-free. What singles out first possession, as long as everyone
  follows the law, is that a good lying free may be taken up (`Open`) and that its holder may go on holding it (`Keep`):
  `lawful_unique`, and each condition is needed.
* **After a wrong** the conditions say nothing, since they speak of what happens if all follow the law:
  `thiefKeeps` meets every one of them. One more condition, that a claim doesn't end by another's act,
  gives the libertarian law after every history, if the others hold after wrongs too (`law_unique`, `closed_differs`). -/

namespace AE.Peace

set_option linter.unusedSectionVars false

variable {R : Type} [DecidableEq R]

/-- A law for one good: after history `h`, may robot `y` hold it in the next round? -/
abbrev Law (R : Type) := Hist R → R → Prop

/-- The history is one in which every robot followed the law: whoever held the good was allowed to. -/
def Lawful (L : Law R) : Hist R → Prop
  | [] => True
  | g :: h => Lawful L h ∧ ∀ y, g = some y → L h y

/-- Every robot has the same rights: renaming the robots renames the permissions. -/
def Universal (L : Law R) : Prop :=
  ∀ σ : R → R, Function.Injective σ → ∀ h y, L (rename σ h) (σ y) ↔ L h y

/-- If everyone follows the law, no two robots may hold a held good next. -/
def ConflictFree (L : Law R) : Prop :=
  ∀ h, Lawful L h → holder h ≠ none → ∀ y z, L h y → L h z → y = z

/-- The same for a good nobody holds too: no race for it either. -/
def RaceFree (L : Law R) : Prop := ∀ h, Lawful L h → ∀ y z, L h y → L h z → y = z

/-- If everyone follows the law, a good nobody holds may be taken up by anyone. -/
def Open (L : Law R) : Prop := ∀ h, Lawful L h → holder h = none → ∀ y, L h y

/-- If everyone follows the law, whoever holds the good may go on holding it. -/
def Keep (L : Law R) : Prop := ∀ h, Lawful L h → ∀ x, holder h = some x → L h x

/-- The libertarian law: a good with no rightful holder is open to all, any other is its rightful holder's. -/
def lib : Law R := fun h y => r h = none ∨ r h = some y

/-! ### Bodies -/

def swap (a b x : R) : R := if x = a then b else if x = b then a else x

theorem swap_injective (a b : R) : Function.Injective (swap a b) := by
  intro x y h
  unfold swap at h
  repeat' split at h
  all_goals simp_all

/-- **Self-ownership from universality.** With a third robot for any two, a universal rule that names a
decider for a body names the body's own robot. -/
theorem body_unique (three : ∀ x y : R, ∃ z, z ≠ x ∧ z ≠ y) (f : R → Holder R)
    (universal : ∀ σ : R → R, Function.Injective σ → ∀ x, f (σ x) = (f x).map σ)
    (x y : R) (h : f x = some y) : y = x := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨z, zx, zy⟩ := three x y
  have u := universal (swap y z) (swap_injective y z) x
  have hx : swap y z x = x := by simp [swap, Ne.symm ne, Ne.symm zx]
  have hy : swap y z y = z := by simp [swap]
  rw [hx, h, Option.map_some, hy] at u
  exact zy (Option.some.inj u).symm

/-- If it names a decider for one body, it does for every body. -/
theorem body_every (three : ∀ x y : R, ∃ z, z ≠ x ∧ z ≠ y) (f : R → Holder R)
    (universal : ∀ σ : R → R, Function.Injective σ → ∀ x, f (σ x) = (f x).map σ)
    (x : R) (h : f x ≠ none) (y : R) : f y = some y := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp h
  have e := body_unique three f universal x w hw
  subst e
  have u := universal (swap w y) (swap_injective w y) w
  have hs : swap w y w = y := by simp [swap]
  rw [hs, hw, Option.map_some, hs] at u
  exact u

/-- With two robots, each deciding for the other is universal too. -/
theorem crossed_universal (σ : Bool → Bool) (hσ : Function.Injective σ) (x : Bool) :
    (some (!(σ x)) : Holder Bool) = (some (!x)).map σ := by
  have h : σ true ≠ σ false := fun e => by cases hσ e
  cases x <;> cases ht : σ true <;> cases hf : σ false <;> simp_all

/-! ### Goods, while everyone follows the law -/

/-- While everyone follows the libertarian law, the rightful holder is the holder. -/
theorem lib_holder : ∀ h : Hist R, Lawful lib h → r h = holder h
  | [], _ => rfl
  | g :: h, l => by
    have ih := lib_holder h l.1
    cases e : r h with
    | none => rw [r_title.p1 g h e]; rfl
    | some x =>
      rw [r_title.p2 g h x e]
      cases g with
      | none =>
        have hh : holder h = some x := ih.symm.trans e
        rw [ite_eq_left ⟨hh, rfl⟩]; rfl
      | some y =>
        have := l.2 y rfl
        simp only [lib, e, reduceCtorEq, false_or, Option.some.injEq] at this
        simp [holder, this]

theorem lib_universal : Universal (lib (R := R)) := by
  intro σ hσ h y
  have inj : ∀ a b, σ a = σ b ↔ a = b := fun a b => ⟨fun e => hσ e, fun e => by rw [e]⟩
  simp only [lib, r_rename σ hσ]
  cases r h <;> simp [inj]

theorem lib_conflictFree : ConflictFree (lib (R := R)) := by
  intro h l held y z hy hz
  rw [← lib_holder h l] at held
  simp only [lib, held, false_or] at hy hz
  exact Option.some.inj (hy.symm.trans hz)

theorem lib_open : Open (lib (R := R)) := fun h l e _ => Or.inl ((lib_holder h l).trans e)

theorem lib_keep : Keep (lib (R := R)) := fun h l _ e => Or.inr ((lib_holder h l).trans e)

/-- **No universal law excludes every race.** With two robots, a universal law under which no two may reach for
a good nobody has held lets no one take it up. So conflict-freedom has to leave the first taking out. -/
theorem no_race_no_use (L : Law R) (u : Universal L) (f : RaceFree L) (a b : R) (hab : a ≠ b) (y : R) :
    ¬ L [] y := by
  intro hy
  have all : ∀ z, L [] z := by
    intro z
    have := (u (swap y z) (swap_injective y z) [] y).mpr hy
    simpa [swap, rename] using this
  exact hab (f [] trivial a b (all a) (all b))

/-- By universality, a good nobody has held is open to all as soon as it is open to one. -/
theorem open_to_one (L : Law R) (u : Universal L) (y : R) (hy : L [] y) (z : R) : L [] z := by
  have := (u (swap y z) (swap_injective y z) [] y).mpr hy
  simpa [swap, rename] using this

/-- **First possession, while everyone follows the law.** A conflict-free law under which a free good may be
taken up and a holder may go on permits exactly what the libertarian law does, after every history in which
it was followed. -/
theorem lawful_unique (L : Law R) (cf : ConflictFree L) (op : Open L) (kp : Keep L) :
    ∀ h, Lawful L h → Lawful lib h ∧ ∀ y, L h y ↔ lib h y := by
  have same : ∀ h, Lawful L h → Lawful lib h → ∀ y, L h y ↔ lib h y := by
    intro h l l' y
    have e := lib_holder h l'
    cases hh : holder h with
    | none => exact ⟨fun _ => lib_open h l' hh y, fun _ => op h l hh y⟩
    | some x =>
      have held : holder h ≠ none := by simp [hh]
      constructor
      · intro hy; rw [cf h l held y x hy (kp h l x hh)]; exact lib_keep h l' x hh
      · intro hy; rw [lib_conflictFree h l' held y x hy (lib_keep h l' x hh)]; exact kp h l x hh
  intro h
  induction h with
  | nil => exact fun l => ⟨trivial, same [] l trivial⟩
  | cons g h ih =>
    intro l
    obtain ⟨l', e⟩ := ih l.1
    have l'' : Lawful lib (g :: h) := ⟨l', fun y hy => (e y).mp (l.2 y hy)⟩
    exact ⟨l'', same _ l l''⟩

/-- No one may ever hold the good. -/
def nobody : Law R := fun _ _ => False

/-- Whoever holds the good leaves it after a round, and then anyone may take it up. -/
def oneRound : Law R := fun h _ => holder h = none

/-- Anyone may hold the good at any time. -/
def anyone : Law R := fun _ _ => True

/-- Whoever holds the good, however it got it, may keep it. -/
def thiefKeeps : Law R := fun h y => holder h = none ∨ holder h = some y

/-- Without `Open`: the law that forbids every use is universal, conflict-free (with no race either), and lets
every holder go on, since it never has one. It differs from the libertarian law at once. -/
theorem nobody_passes (a : R) : Universal (nobody (R := R)) ∧ RaceFree (nobody (R := R)) ∧
    ConflictFree (nobody (R := R)) ∧ Keep (nobody (R := R)) ∧ ¬ nobody [] a ∧ lib [] a := by
  refine ⟨fun _ _ _ _ => Iff.rfl, fun _ _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim, ?_, id, Or.inl rfl⟩
  intro h l x e
  cases h with
  | nil => cases e
  | cons g h => exact l.2 x e

/-- Without `Keep`: use by single rounds is universal, conflict-free and open, and takes the good from its
holder after one round, with no force by anyone. -/
theorem oneRound_passes (a : R) : Universal (oneRound (R := R)) ∧ ConflictFree (oneRound (R := R)) ∧
    Open (oneRound (R := R)) ∧ Lawful oneRound [some a] ∧ ¬ oneRound [some a] a ∧ lib [some a] a := by
  refine ⟨?_, fun _ _ held _ _ h => absurd h held, fun _ _ e _ => e, ⟨trivial, fun _ _ => rfl⟩, ?_, ?_⟩
  · intro σ _ h y; simp [oneRound, holder_rename]
  · simp [oneRound, holder]
  · simp [lib, r]

/-- Without `ConflictFree`: the commons meets the rest. -/
theorem anyone_passes (a b : R) (hab : a ≠ b) : Universal (anyone (R := R)) ∧ Open (anyone (R := R)) ∧
    Keep (anyone (R := R)) ∧ ¬ ConflictFree (anyone (R := R)) := by
  refine ⟨fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, ?_⟩
  intro cf
  exact hab (cf [some a] ⟨trivial, fun _ _ => trivial⟩ (by simp [holder]) a b trivial trivial)

/-! ### Goods, after a wrong -/

/-- **The conditions are silent about wrongs.** A law under which a taker keeps what it took is universal,
conflict-free, open and lets holders go on, so it agrees with the libertarian law as long as both are followed. They part
once `b` has taken the good from `a`. -/
theorem thiefKeeps_passes (a b : R) (hab : a ≠ b) : Universal (thiefKeeps (R := R)) ∧
    ConflictFree (thiefKeeps (R := R)) ∧ Open (thiefKeeps (R := R)) ∧ Keep (thiefKeeps (R := R)) ∧
    thiefKeeps [some b, some a] b ∧ ¬ lib [some b, some a] b := by
  refine ⟨?_, ?_, fun _ _ e _ => Or.inl e, fun _ _ _ e => Or.inr e, Or.inr rfl, ?_⟩
  · intro σ hσ h y
    have inj : ∀ a b, σ a = σ b ↔ a = b := fun a b => ⟨fun e => hσ e, fun e => by rw [e]⟩
    simp only [thiefKeeps, holder_rename]
    cases holder h <;> simp [inj]
  · intro h _ held y z hy hz
    simp only [thiefKeeps, held, false_or] at hy hz
    exact Option.some.inj (hy.symm.trans hz)
  · simp [lib, (title_needs_p2 a b hab).2.2.2, hab]

/-- Only `x` may hold the good next. -/
def Only (L : Law R) (h : Hist R) (x : R) : Prop := ∀ y, L h y ↔ y = x

/-- The good is open to all. -/
def Free (L : Law R) (h : Hist R) : Prop := ∀ y, L h y

/-- The conditions with wrongs included. A good starts open. One taken or kept by permission is its
holder's alone (`ConflictFree` and `Keep`, whatever wrongs came before). An open good left lying stays open, and one its
only claimant held and let go is open again (`Open`). And *independence*: a robot's sole claim doesn't end by
anything but its own letting go. -/
structure Settled (L : Law R) : Prop where
  start : Free L []
  idle : ∀ h, Free L h → Free L (none :: h)
  release : ∀ h x, Only L h x → holder h = some x → Free L (none :: h)
  permitted : ∀ h x, L h x → Only L (some x :: h) x
  independent : ∀ h x g, Only L h x → ¬ (holder h = some x ∧ g = none) → Only L (g :: h) x

theorem lib_free (h : Hist R) (e : r h = none) : Free lib h := fun _ => Or.inl e

theorem lib_only (h : Hist R) (x : R) (e : r h = some x) : Only lib h x := by
  intro y; simp only [lib, e, reduceCtorEq, false_or, Option.some.injEq]; exact eq_comm

/-- **The libertarian law is the only one that meets them**, after every history, wrongs included. -/
theorem law_unique (L : Law R) (s : Settled L) (h : Hist R) (y : R) : L h y ↔ lib h y := by
  have key : ∀ h : Hist R, (r h = none → Free L h) ∧ ∀ x, r h = some x → Only L h x := by
    intro h
    induction h with
    | nil => exact ⟨fun _ => s.start, fun x e => by cases e⟩
    | cons g h ih =>
      cases e : r h with
      | none =>
        rw [r_title.p1 g h e]
        exact ⟨fun hg => hg ▸ s.idle h (ih.1 e), fun x hg => hg ▸ s.permitted h x (ih.1 e x)⟩
      | some z =>
        rw [r_title.p2 g h z e]
        by_cases c : holder h = some z ∧ g = none
        · rw [ite_eq_left c]
          exact ⟨fun _ => c.2 ▸ s.release h z (ih.2 z e) c.1, fun x hx => by cases hx⟩
        · rw [ite_eq_right c]
          exact ⟨fun hx => (by cases hx), fun x hx => Option.some.inj hx ▸ s.independent h z g (ih.2 z e) c⟩
  cases e : r h with
  | none => exact ⟨fun _ => lib_free h e y, fun _ => (key h).1 e y⟩
  | some x => rw [(key h).2 x e y, lib_only h x e y]

/-- The libertarian law meets them, with two robots or more. -/
theorem lib_settled (a b : R) (hab : a ≠ b) : Settled (lib (R := R)) := by
  have only : ∀ (h : Hist R) (x : R), Only lib h x → r h = some x := by
    intro h x o
    cases e : r h with
    | none => exact absurd (((o a).mp (Or.inl e)).trans ((o b).mp (Or.inl e)).symm) hab
    | some z => rw [(o z).mp (Or.inr e)]
  have free : ∀ h, Free (lib (R := R)) h → r h = none := by
    intro h f
    cases e : r h with
    | none => rfl
    | some z =>
      have ha := (lib_only h z e a).mp (f a)
      have hb := (lib_only h z e b).mp (f b)
      exact absurd (ha.trans hb.symm) hab
  refine ⟨lib_free [] rfl, ?_, ?_, ?_, ?_⟩
  · intro h f; exact lib_free _ (r_title.p1 none h (free h f))
  · intro h x o hh
    apply lib_free
    rw [r_title.p2 none h x (only h x o)]; simp [hh]
  · intro h x hx
    apply lib_only
    cases hx with
    | inl e => exact r_title.p1 _ h e
    | inr e => rw [r_title.p2 _ h x e]; simp
  · intro h x g o c
    apply lib_only
    rw [r_title.p2 g h x (only h x o), ite_eq_right c]

/-- Independence is what `thiefKeeps` lacks: it meets the other four, for two robots or more. -/
theorem independence_needed (a b : R) (hab : a ≠ b) :
    Free (thiefKeeps (R := R)) [] ∧ (∀ h, Free (thiefKeeps (R := R)) h → Free thiefKeeps (none :: h)) ∧
    (∀ h x, Only (thiefKeeps (R := R)) h x → holder h = some x → Free thiefKeeps (none :: h)) ∧
    (∀ h x, thiefKeeps (R := R) h x → Only thiefKeeps (some x :: h) x) ∧
    Only thiefKeeps [some a] a ∧ ¬ Only thiefKeeps [some b, some a] a := by
  have one : ∀ (h : Hist R) x, Only thiefKeeps (some x :: h) x := by
    intro h x y; simp only [thiefKeeps, holder, reduceCtorEq, false_or, Option.some.injEq]; exact eq_comm
  refine ⟨fun _ => Or.inl rfl, fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ => Or.inl rfl, fun h x _ => one h x,
    one [] a, ?_⟩
  intro o
  exact hab ((o b).mp (Or.inr rfl)).symm

/-! **The conditions have to hold after wrongs too.** `ConflictFree`, `Open` and `Keep` speak of histories in which
everyone followed the law. With independence added for every history, they still don't give the libertarian law:
`closed` keeps every good its rightful holder's, but once any wrong has been done, a good set free is closed to all.
`Settled` excludes it by asking that a good let go is open again, whatever came before. -/

/-- The rightful holder's good is its own; a free good is open to all only if no wrong has been done. -/
def closed : Law R := fun h y => r h = some y ∨ (r h = none ∧ Lawful lib h)

theorem closed_lib (h : Hist R) (y : R) (c : closed h y) : lib h y := c.elim Or.inr (fun e => Or.inl e.1)

theorem closed_lawful (h : Hist R) : Lawful closed h → Lawful lib h := by
  induction h with
  | nil => exact id
  | cons g h ih => exact fun l => ⟨ih l.1, fun y e => closed_lib h y (l.2 y e)⟩

theorem closed_passes : ConflictFree (closed (R := R)) ∧ Open (closed (R := R)) ∧ Keep (closed (R := R)) :=
  ⟨fun h l n y z a b => lib_conflictFree h (closed_lawful h l) n y z (closed_lib h y a) (closed_lib h z b),
   fun h l e _ => Or.inr ⟨(lib_holder h (closed_lawful h l)).trans e, closed_lawful h l⟩,
   fun h l _ e => Or.inl ((lib_holder h (closed_lawful h l)).trans e)⟩
/-- It is independent after every history: a sole claim ends only by its holder's letting go. -/
theorem closed_independent (a b : R) (hab : a ≠ b) (h : Hist R) (x : R) (g : Holder R)
    (o : Only closed h x) (c : ¬ (holder h = some x ∧ g = none)) : Only closed (g :: h) x := by
  have e : r h = some x := by
    cases e : r h with
    | none =>
      have hx : closed h x := (o x).mpr rfl
      rcases hx with hx | hx
      · rw [e] at hx; cases hx
      · exact absurd (((o a).mp (Or.inr hx)).trans ((o b).mp (Or.inr hx)).symm) hab
    | some z => rw [(o z).mp (Or.inl e)]
  have e' : r (g :: h) = some x := by rw [r_title.p2 g h x e, ite_eq_right c]
  intro y
  simp only [closed, e', Option.some.injEq, reduceCtorEq, false_and, or_false]; exact eq_comm
/-- `a` takes the good up, `b` seizes it, `a` recovers it and lets it go: open to `b` under the libertarian law, closed here. -/
theorem closed_differs (a b : R) (hab : a ≠ b) :
    lib [none, some a, some b, some a] b ∧ ¬ closed [none, some a, some b, some a] b := by
  have hr : r ([none, some a, some b, some a] : Hist R) = none := by simp [r, holder, Ne.symm hab]
  refine ⟨Or.inl hr, ?_⟩
  rintro (h | ⟨_, l⟩)
  · rw [hr] at h; cases h
  · have := l.1.1.2 b rfl
    simp [lib, r, hab] at this

/-! ### The rivals fail the self-application test -/

/-- Each rival denies the good to a robot whose counted dialogue stands on it. -/
theorem rivals_refuted (a b : R) (hab : a ≠ b) :
    (∃ (q : Hist R) (z : R), covers z q ∧ ¬ nobody q z) ∧
    (∃ (q : Hist R) (z : R), covers z q ∧ ¬ oneRound q z) ∧
    ∃ (q : Hist R) (z : R), covers z q ∧ ¬ thiefKeeps q z := by
  have hr : r ([some a] : Hist R) = some a := by simp [r]
  have ca : covers a ([some a] : Hist R) := by
    obtain ⟨z, hz, cz, _⟩ := verdict [some a] (by simp [holder])
    rw [hr] at hz; cases hz; exact cz
  have cb : covers a ([some b, some a] : Hist R) := by
    obtain ⟨z, hz, cz, _⟩ := verdict [some b, some a] (by simp [holder])
    rw [(title_needs_p2 a b hab).2.2.2] at hz; cases hz; exact cz
  refine ⟨⟨_, a, ca, id⟩, ⟨_, a, ca, by simp [oneRound, holder]⟩, ⟨_, a, cb, ?_⟩⟩
  simp [thiefKeeps, holder, Ne.symm hab]

end AE.Peace

/-! ## How proposals are counted (R17)

Publicity says that a justified rule permits every proposal of it. `publicity_by_use` counts proposals by who makes them
and from what. A critic may count them by what they say, so that "every proposal" is met when each content can be put
from somewhere. Here acts of proposing are told apart by any function `says`, coarse or fine.

* Counting by content still protects whatever every act uses, the proposer's body above all (`common_protected`), so
  the results about bodies don't depend on the choice.
* The two ways agree for every rule exactly when no two acts count as one (`count_agree_iff`). Any coarser way
  passes a rule that forbids some act of proposing that very rule (`coarse_self_violation`). Only counting by acts excludes
  a rule at odds with its own advocacy, which is what a performative contradiction is: one between what is said and the
  act of saying it.
* The cost: a rule that only limits when or where a holder may argue from what it holds is refuted too
  (`quiet_hours`). -/

namespace AE.Count

variable {A C U : Type}

/-- An act is permitted if every use it makes is. -/
def Permitted (uses : A → U → Prop) (allowed : U → Prop) (a : A) : Prop := ∀ u, uses a u → allowed u

/-- Every act of proposing the rule is permitted. -/
def ByActs (uses : A → U → Prop) (allowed : U → Prop) : Prop := ∀ a, Permitted uses allowed a

/-- Whatever an act says can be said by some permitted act. -/
def ByContent (says : A → C) (uses : A → U → Prop) (allowed : U → Prop) : Prop :=
  ∀ a, ∃ b, says b = says a ∧ Permitted uses allowed b

theorem acts_content (says : A → C) (uses : A → U → Prop) (allowed : U → Prop) (h : ByActs uses allowed) :
    ByContent says uses allowed := fun a => ⟨a, rfl, h a⟩

/-- What every act uses is protected, however proposals are counted. -/
theorem common_protected (says : A → C) (uses : A → U → Prop) (allowed : U → Prop) (u : U) (a : A)
    (common : ∀ b, uses b u) (h : ByContent says uses allowed) : allowed u :=
  let ⟨b, _, p⟩ := h a; p u (common b)

/-- If two acts count as one proposal, some rule passes that forbids one of them: an act of proposing it breaks it. -/
theorem coarse_self_violation (says : A → C) (a b : A) (ne : a ≠ b) (same : says a = says b) :
    ∃ allowed : A → Prop, ByContent says (fun x u => u = x) allowed ∧
      ¬ Permitted (fun x u => u = x) allowed a := by
  refine ⟨(· ≠ a), fun x => ?_, fun p => p a rfl rfl⟩
  by_cases e : x = a
  · exact ⟨b, by rw [e, same], fun u hu => hu ▸ Ne.symm ne⟩
  · exact ⟨x, rfl, fun u hu => hu ▸ e⟩

/-- **Counting by content agrees with counting by acts, for every rule, exactly when it tells all acts apart.** -/
theorem count_agree_iff (says : A → C) :
    (∀ allowed : A → Prop, ByContent says (fun x u => u = x) allowed → ByActs (fun x u => u = x) allowed) ↔
      Function.Injective says := by
  constructor
  · intro h a b same
    apply Classical.byContradiction
    intro ne
    obtain ⟨allowed, p, n⟩ := coarse_self_violation says a b ne same
    exact n (h allowed p a)
  · intro inj allowed h a
    obtain ⟨b, e, p⟩ := h a
    exact inj e ▸ p

/-- Silence in one round: the same content can be put in the next, so counting by content passes it, and counting by
acts refutes it. -/
theorem quiet_hours (t : Nat) : ByContent (fun _ => ()) (fun x u => u = x) (· ≠ t) ∧
    ¬ ByActs (fun x u => u = x) (· ≠ t) :=
  ⟨fun _ => ⟨t + 1, rfl, fun u hu => by omega⟩, fun h => h t t rfl rfl⟩

end AE.Count

/-! ## Two criticisms, checked (docs/criticisms.md)

* `test_is_tenure`: the self-application test on standards says the same as the characterisation's conclusion,
  that the one covered is `r`'s robot, restricted to the first holder's tenure. So `characterise` extends that
  verdict from first holders to later ones, by fresh start; it doesn't find it in something weaker.
* `barred_when_all_owned`, `own_room_needs_enough`: under exclusive titles, a robot with title to no room may
  argue nowhere except by a holder's leave, and each robot has a room of its own only if there are as many
  rooms as robots. So if universality speaks of robots, not only of robots that hold something, exclusive title
  to all the room fails it. -/

namespace AE.Critic

variable {R K : Type}

theorem test_is_tenure [DecidableEq R] (sel : AE.Hist R → Nat → Prop) :
    AE.SelfApplication sel ↔
      ∀ (q : AE.Hist R) (x : R), AE.holder (q.drop (q.length - 1)) = some x → ∀ k, k < q.length →
        ¬ AE.lets x (q.drop k) (q.length - 1 - k) →
        ∀ y, (AE.coversAt q (sel q) k y ↔ AE.r (q.drop k) = some y) := by
  constructor
  · intro h q x hx k hk nl y
    rw [h q x hx k hk nl y, AE.r_first q x hx k hk nl]
    exact ⟨fun e => by rw [e], fun e => (Option.some.inj e).symm⟩
  · intro h q x hx k hk nl y
    rw [h q x hx k hk nl y, AE.r_first q x hx k hk nl]
    exact ⟨fun e => (Option.some.inj e).symm, fun e => by rw [e]⟩

/-- One robot has title to every room: no other may argue in any. -/
theorem barred_when_all_owned [DecidableEq R] (hist : K → AE.Hist R) (a x : R) (ne : x ≠ a)
    (all : ∀ k, AE.r (hist k) = some a) : ¬ ∃ k, AE.r (hist k) = some x ∨ AE.r (hist k) = none := by
  rintro ⟨k, h | h⟩ <;> rw [all k] at h
  · exact ne (Option.some.inj h).symm
  · cases h

/-- If every robot has a room that is its own, the rooms are at least as many as the robots. -/
theorem own_room_needs_enough (title : K → Option R) (each : ∀ x, ∃ k, title k = some x) :
    ∃ f : R → K, Function.Injective f := by
  refine ⟨fun x => (each x).choose, fun x y e => ?_⟩
  have hx := (each x).choose_spec
  have hy := (each y).choose_spec
  have e' : (each x).choose = (each y).choose := e
  rw [e'] at hx
  exact Option.some.inj (hx.symm.trans hy)

end AE.Critic

/-! ## Room for those who hold nothing (R18, #62; docs/criticisms.md 2)

A rule says, after each history of the rooms, who may use each room next. It may read the history's length, so
turns by the clock are rules of the model's form (D3).
* `TenureAt`: a robot that has held the room in every round so far may use it next, and no one else may. It is
  the least that the self-application test and first possession give a holder.
* `Secure`: whatever happens, every robot will have, from any time on, a stretch of any finite length in which the rule
  lets it use some room. No one's leave is needed, since the rule gives it whatever the others do. This is R18, universality read over robots, not
  over the proposals that holders can make.

The two conflict, and the price is exactly one room. No rule gives tenure in every room and is secure
(`tenure_bars`); for any room, some rule is secure and keeps first possession in all the others (`forum_secure`,
`forum_elsewhere`), for any finite or countable population, later arrivals included. Waiting is the cost: with turns, no bound on it
serves dialogues of every length (`no_bounded_wait`); if their length is bounded, so is the wait (`bounded_wait`).
If arguing in a room leaves place for others to argue there, no one need wait (`shared_secure`).

Who goes first has to come from outside the rule. Where nothing yet tells the robots apart, a rule that treats them alike and
admits one at a time admits no one, so it isn't secure (`impartial_bars`). The forum therefore takes an order of the robots
as given. Every order serves everyone, and the rule treats robots alike once the order is drawn (`forum_impartial`). Nor can every
act of arguing be permitted where one at a time may use the only room (`not_every_act`): the forum gives a chance to each, not leave
to each act. -/

namespace AE.Room

variable {R K : Type}

/-- After the rounds so far, newest first: who may use each room next. -/
abbrev Rule (K R : Type) := List (K → Option R) → K → R → Prop

def TenureAt (L : Rule K R) (k : K) : Prop :=
  ∀ h a, h ≠ [] → (∀ g ∈ h, g k = some a) → ∀ y, L h k y ↔ y = a

/-- The first `n` rounds of a course of events, newest first. -/
def upto (ω : Nat → K → Option R) : Nat → List (K → Option R)
  | 0 => []
  | n + 1 => ω n :: upto ω n

theorem upto_length (ω : Nat → K → Option R) : ∀ n, (upto ω n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (upto_length ω n)

def Secure (L : Rule K R) : Prop :=
  ∀ (ω : Nat → K → Option R) (x : R) (t len : Nat), ∃ s k, t ≤ s ∧ ∀ i, i < len → L (upto ω (s + i)) k x

/-- **Tenure in every room bars someone for good.** If one robot takes every room and lets none go, another may never
use any. -/
theorem tenure_bars (L : Rule K R) (a x : R) (ne : x ≠ a) (ten : ∀ k, TenureAt L k) :
    (∀ n, 0 < n → ∀ k, ¬ L (upto (fun _ _ => some a) n) k x) ∧ ¬ Secure L := by
  have all : ∀ n, ∀ g ∈ upto (fun (_ : Nat) (_ : K) => some a) n, ∀ k, g k = some a := by
    intro n
    induction n with
    | zero => intro g hg; cases hg
    | succ n ih =>
      intro g hg k
      rcases List.mem_cons.1 hg with e | e
      · rw [e]
      · exact ih g e k
  have bar : ∀ n, 0 < n → ∀ k, ¬ L (upto (fun _ _ => some a) n) k x := by
    intro n hn k p
    refine ne ((ten k _ a ?_ (fun g hg => all n g hg k) x).1 p)
    intro e
    have := upto_length (fun (_ : Nat) (_ : K) => some a) n
    rw [e] at this
    simp at this
    omega
  refine ⟨bar, fun sec => ?_⟩
  obtain ⟨s, k, hs, p⟩ := sec (fun _ _ => some a) x 1 1
  exact bar (s + 0) (by omega) k (p 0 (by omega))

/-- First possession, room by room: the entitled robot, or anyone if there is none. -/
def possession [DecidableEq R] : Rule K R := fun h k y =>
  AE.r (h.map (· k)) = some y ∨ AE.r (h.map (· k)) = none

theorem possession_tenure [DecidableEq R] (k : K) : TenureAt (possession (R := R)) k := by
  intro h a ne all y
  have e : ∀ h : List (K → Option R), h ≠ [] → (∀ g ∈ h, g k = some a) → AE.r (h.map (· k)) = some a := by
    intro h
    induction h with
    | nil => intro ne _; exact absurd rfl ne
    | cons g h ih =>
      intro _ all
      have hg := all g (List.mem_cons_self ..)
      cases h with
      | nil => simp [AE.r, hg]
      | cons g' h' =>
        have := ih (by simp) (fun u hu => all u (List.mem_cons_of_mem _ hu))
        rw [List.map_cons, AE.r, this, hg]
        simp
  rw [possession, e h ne all]
  simp [eq_comm]

/-- Whose turn it is at time `t`, robots numbered. Block `b` is the times from `2^b` to `2^(b+1)`; block `2^m + x`, with
`x < 2^m`, is robot `x`'s. Every robot has infinitely many blocks, and they grow without bound. -/
def turn (t : Nat) : Nat := t.log2 - 2 ^ t.log2.log2

theorem log2_block (b i : Nat) (h : i < 2 ^ b) : (2 ^ b + i).log2 = b := by
  have p : 0 < 2 ^ b := Nat.two_pow_pos b
  refine (Nat.log2_eq_iff (by omega)).2 ⟨by omega, ?_⟩
  rw [Nat.pow_succ]; omega

variable [DecidableEq R]

/-- One room (`k0`) is a forum, used by turns in the order `π`; the others are held by first possession. -/
def forum [DecidableEq K] (π : R → Nat) (k0 : K) : Rule K R := fun h k y =>
  if k = k0 then π y = turn h.length else possession h k y

/-- **One forum serves everyone**, whatever the order, whoever comes later, and whatever anyone does. -/
theorem forum_secure [DecidableEq K] (π : R → Nat) (k0 : K) : Secure (forum π k0) := by
  intro ω y t len
  let x := π y
  let m := x + t + len
  have hm : m < 2 ^ m := Nat.lt_two_pow_self
  let b := 2 ^ m + x
  have hb : b < 2 ^ b := Nat.lt_two_pow_self
  have hxm : x ≤ m := by omega
  refine ⟨2 ^ b, k0, by omega, fun i hi => ?_⟩
  have e1 : (2 ^ b + i).log2 = b := log2_block b i (by omega)
  have e2 : b.log2 = m := log2_block m x (by omega)
  simp only [forum, ite_true, upto_length, turn, e1, e2]
  omega

/-- Outside the forum nothing changes, so title lasts there as in the core. -/
theorem forum_elsewhere [DecidableEq K] (π : R → Nat) (k0 k : K) (ne : k ≠ k0) :
    (∀ h y, forum π k0 h k y ↔ possession h k y) ∧ TenureAt (forum π k0) k := by
  have e : ∀ h y, forum π k0 h k y ↔ possession h k y := by intro h y; simp [forum, ne]
  exact ⟨e, fun h a hn all y => (e h y).trans (possession_tenure k h a hn all y)⟩

/-- If the order gives each robot its own place, the forum is used by one at a time. -/
theorem forum_exclusive [DecidableEq K] (π : R → Nat) (inj : Function.Injective π) (k0 : K) (h : List (K → Option R))
    (y z : R) (hy : forum π k0 h k0 y) (hz : forum π k0 h k0 z) : y = z := by
  simp only [forum, ite_true] at hy hz
  exact inj (hy.trans hz.symm)

/-- Rename the robots in every round. -/
def renameAll (σ : R → R) (h : List (K → Option R)) : List (K → Option R) := h.map (fun g k => (g k).map σ)

/-- The rule treats robots alike: renaming them in the history renames who may use what. -/
def Impartial (L : Rule K R) : Prop :=
  ∀ σ : R → R, Function.Injective σ → ∀ h k y, L (renameAll σ h) k (σ y) ↔ L h k y

omit [DecidableEq R] in
theorem renameAll_empty (σ : R → R) : ∀ n, renameAll σ (upto (fun _ (_ : K) => (none : Option R)) n) =
    upto (fun _ _ => none) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [renameAll, upto, List.map_cons, Option.map_none] at ih ⊢; rw [ih]

/-- **An impartial rule can't choose who goes first.** Where no one has held anything, it admits all or none, so one that admits
one at a time admits no one, for as long as nothing happens; it isn't secure. -/
theorem impartial_bars (L : Rule K R) (imp : Impartial L) (one : ∀ h k y z, L h k y → L h k z → y = z)
    (a b : R) (ne : a ≠ b) :
    (∀ n k x, ¬ L (upto (fun _ _ => none) n) k x) ∧ ¬ Secure L := by
  have key : ∀ n k x, ¬ L (upto (fun _ _ => none) n) k x := by
    intro n k x p
    obtain ⟨z, hz⟩ : ∃ z, z ≠ x := by
      by_cases e : a = x
      · exact ⟨b, fun h => ne (e.trans h.symm)⟩
      · exact ⟨a, e⟩
    have q := (imp (AE.Peace.swap x z) (AE.Peace.swap_injective x z) _ k x).2 p
    rw [renameAll_empty] at q
    have e := one _ _ _ _ q p
    simp [AE.Peace.swap] at e
    exact hz e
  refine ⟨key, fun s => ?_⟩
  obtain ⟨s, k, _, p⟩ := s (fun _ _ => none) a 0 1
  exact key (s + 0) k a (p 0 (by omega))

/-- Given the order, the forum treats robots alike: rename them in the history and in the order, and the turns are renamed. -/
theorem forum_impartial [DecidableEq K] (π : R → Nat) (k0 : K) (σ τ : R → R) (hσ : Function.Injective σ)
    (inv : ∀ y, τ (σ y) = y) (h : List (K → Option R)) (k : K) (y : R) :
    forum (fun z => π (τ z)) k0 (renameAll σ h) k (σ y) ↔ forum π k0 h k y := by
  by_cases e : k = k0
  · simp [forum, e, inv, renameAll]
  · have m : (renameAll σ h).map (· k) = AE.rename σ (h.map (· k)) := by
      simp [renameAll, AE.rename, List.map_map, Function.comp_def]
    simp only [forum, e, ite_false, possession, m, AE.r_rename σ hσ]
    cases AE.r (h.map (· k)) with
    | none => simp
    | some z => simp; exact ⟨fun q => hσ q, fun q => by rw [q]⟩

omit [DecidableEq R] in
/-- Where one at a time may use a room, two robots' acts of arguing there can't both be permitted at once. -/
theorem not_every_act (L : Rule K R) (h : List (K → Option R)) (k : K) (one : ∀ y z, L h k y → L h k z → y = z)
    (a b : R) (ne : a ≠ b) : ¬ ∀ x, L h k x :=
  fun all => ne (one a b (all a) (all b))

omit [DecidableEq R]

/-- **No bound on waiting.** In one room used by one robot at a time, no bound `w` on the wait serves two robots for
dialogues of every length. With `w = 0`: they can't both start at once. -/
theorem no_bounded_wait (may : Nat → R → Prop) (one : ∀ t x y, may t x → may t y → x = y) (a b : R) (ne : a ≠ b)
    (w : Nat) : ¬ ∀ x t len, ∃ s, t ≤ s ∧ s ≤ t + w ∧ ∀ i, i < len → may (s + i) x := by
  intro h
  obtain ⟨s, _, _, hb⟩ := h b 0 (w + 1)
  obtain ⟨u, h1, h2, ha⟩ := h a s 1
  have q := hb (u - s) (by omega)
  rw [show s + (u - s) = u by omega] at q
  exact ne (one u a b (ha 0 (by omega)) q)

/-- With dialogues of at most `len` rounds and `n` robots, equal turns of `len` rounds leave no one waiting more than
two cycles. -/
theorem bounded_wait (n len x t : Nat) (hx : x < n) (hl : 0 < len) :
    ∃ s, t ≤ s ∧ s ≤ t + 2 * (len * n) ∧ ∀ i, i < len → (s + i) / len % n = x := by
  have hc : 0 < len * n := Nat.mul_pos hl (by omega)
  refine ⟨len * (n * (t / (len * n) + 1) + x), ?_, ?_, ?_⟩
  · have h1 := Nat.div_add_mod t (len * n)
    have h2 := Nat.mod_lt t hc
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_add (len * n)]
    omega
  · have h1 := Nat.div_add_mod t (len * n)
    have h3 : len * x ≤ len * n := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_add (len * n)]
    omega
  · intro i hi
    rw [Nat.mul_add_div hl, Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

/-- If arguing in a room leaves place for others, a room open to all serves everyone at once. -/
theorem shared_secure (k0 : K) (L : Rule K R) (shared : ∀ h y, L h k0 y) :
    ∀ ω x t len, ∀ i, i < len → L (upto ω (t + i)) k0 x :=
  fun _ _ _ _ _ _ => shared _ _

end AE.Room

/-! ## From permission to a claim, and from a claim to title (R19, #63; docs/criticisms.md 3)

Three things are easily run together (Hohfeld): a *liberty* to use a thing (the rule permits it), a *claim* that others
not use it (the rule forbids them), and *title*, a claim that outlasts a taking. Each needs its own premise.
* Publicity gives liberties only. The rule that permits everything to everyone permits every proposal, and lets
  anyone stop it (`liberty_without_claim`).
* `SecureUse` (R19): a use is permitted, and nothing that would stop it is. Where one's use stops another's (F4), that is
  exactly exclusive permission, R2 (`secure_iff_exclusive`). Where it doesn't, as with copies or a shared room, everyone is
  secure at once and no one has an exclusive claim (`secure_shared`).
* Security of each use while it lasts fixes the rule wherever a good is held (`act_secure_fixes`), and while no one takes
  from a holder it is first possession (`peaceful_title`). After a taking it protects the taker (`taker_secure`), so it
  contradicts title there (`security_not_title`). What sides with the first holder is which dialogue counts: R1 and R4. -/

namespace AE.Claim

variable {R K : Type}

/-- `may y j`: the rule permits `y` to use `j`. `stops y j x k`: `y`'s using `j` would stop `x`'s using `k`. -/
def SecureUse (may : R → K → Prop) (stops : R → K → R → K → Prop) (x : R) (k : K) : Prop :=
  may x k ∧ ∀ y j, stops y j x k → ¬ may y j

/-- One's use of a thing stops another's use of the same thing, and nothing else does (F4). -/
def rival (y : R) (j : K) (x : R) (k : K) : Prop := j = k ∧ y ≠ x

/-- **Permission isn't a claim.** A rule that permits everything permits every proposal, and no use is secure. -/
theorem liberty_without_claim (a b : R) (ne : a ≠ b) :
    (∀ (x : R) (k : K), (fun _ _ => True : R → K → Prop) x k) ∧
      ∀ (x : R) (k : K), ¬ SecureUse (fun _ _ => True) rival x k := by
  refine ⟨fun _ _ => trivial, fun x k s => ?_⟩
  by_cases e : a = x
  · exact s.2 b k ⟨rfl, fun h => ne (e.trans h.symm)⟩ trivial
  · exact s.2 a k ⟨rfl, e⟩ trivial

/-- **R2 from security and rivalry.** Where use is rival, a use is secure exactly when the rule permits it to its user
and to no one else. -/
theorem secure_iff_exclusive (may : R → K → Prop) (x : R) (k : K) :
    SecureUse may rival x k ↔ ∀ y, may y k ↔ y = x := by
  constructor
  · intro s y
    constructor
    · intro h
      exact Classical.byContradiction fun ne => s.2 y k ⟨rfl, ne⟩ h
    · intro e; rw [e]; exact s.1
  · intro h
    refine ⟨(h x).2 rfl, fun y j st p => ?_⟩
    obtain ⟨e, ne⟩ := st
    subst e
    exact ne ((h y).1 p)

/-- Where no use stops another, a rule open to all makes everyone secure at once. -/
theorem secure_shared (x : R) (k : K) : SecureUse (fun _ _ => True) (fun _ _ _ _ => False) x k :=
  ⟨trivial, fun _ _ s => s.elim⟩

variable [DecidableEq R]

/-- Every present use is secure: whoever holds the good may go on, and no one else may use it. -/
def ActSecure (L : AE.Hist R → R → Prop) : Prop :=
  ∀ h x, AE.holder h = some x → ∀ y, L h y ↔ y = x

/-- Present possession: the one who holds it, or anyone if no one does. -/
def present (h : AE.Hist R) (y : R) : Prop := AE.holder h = some y ∨ AE.holder h = none

omit [DecidableEq R] in
theorem present_secure : ActSecure (present (R := R)) := by
  intro h x e y
  simp [present, e, eq_comm]

omit [DecidableEq R] in
/-- It is the only rule, wherever the good is held. -/
theorem act_secure_fixes (L : AE.Hist R → R → Prop) (s : ActSecure L) (h : AE.Hist R) (held : AE.holder h ≠ none)
    (y : R) : L h y ↔ present h y := by
  cases e : AE.holder h with
  | none => exact absurd e held
  | some x => rw [s h x e y, present_secure h x e y]

/-- No one took the good from its holder: it changed hands only by being let go and taken up. -/
def Peaceful : AE.Hist R → Prop
  | [] => True
  | g :: h => (AE.holder h = none ∨ g = AE.holder h ∨ g = none) ∧ Peaceful h

/-- **While no one takes from a holder, present possession is first possession.** -/
theorem peaceful_title : ∀ h : AE.Hist R, Peaceful h → AE.r h = AE.holder h := by
  intro h
  induction h with
  | nil => intro _; rfl
  | cons g h ih =>
    intro p
    have e := ih p.2
    rcases p.1 with q | q | q
    · have e' := e.trans q
      show AE.r (g :: h) = g
      simp [AE.r, e']
    · have e' : g = AE.r h := q.trans e.symm
      show AE.r (g :: h) = g
      simp [AE.r, ← e']
    · show AE.r (g :: h) = g
      simp [AE.r, e, q]

/-- After a taking, a rule that secures every present use protects the taker. -/
theorem taker_secure (L : AE.Hist R → R → Prop) (s : ActSecure L) (a b : R) (ne : a ≠ b) :
    L [some b, some a] b ∧ ¬ L [some b, some a] a ∧ AE.r [some b, some a] = some a := by
  refine ⟨(s _ b rfl b).2 rfl, fun h => ne ((s _ b rfl a).1 h), ?_⟩
  simp [AE.r, AE.holder, ne.symm]

/-- **So security doesn't give title.** No rule secures every present use and also keeps the good for the one entitled
to it after a taking. -/
theorem security_not_title (a b : R) (ne : a ≠ b) (L : AE.Hist R → R → Prop) (s : ActSecure L) :
    ¬ ∀ h x, AE.r h = some x → L h x :=
  fun t => (taker_secure L s a b ne).2.1 (t _ a (taker_secure L s a b ne).2.2)

end AE.Claim

/-! ## Scarcity: what can be met, and what a failure shows (R20, #64, #65)

A demand that no rule could meet counts against no rule (R20, ought implies can). So a rule is at fault for leaving someone out
only if another would leave out no one it serves and serve someone more (`Faulted`). Where some rule serves everyone, that is the plain demand
to serve everyone (`full_when_possible`).
* Things used up, or needed all at once: everyone can be served exactly when there are as many units as robots (`all_at_once_iff`).
  With fewer, any way of giving every unit to someone different is beyond reproach (`scarce_unfaulted`), so the demand doesn't choose.
* Nor can an impartial rule: where nothing tells the robots apart it gives no one anything (`impartial_serves_none`), and is
  at fault for that. Choosing needs an order from outside, such as a lottery or who came first.
* A reserve: with `s` units kept back from title, everyone can be served whatever others have title to, exactly when there are at most
  `s + 1` robots (`reserve_iff`). So the price for `n` robots is `n - 1` units, fixed in advance, and one arrival
  can make a reserve too small (`reserve_arrival`). A room needs no such reserve, since it is there again after use. -/

namespace AE.Scarce

/-- Some other rule serves everyone this one serves, and someone more. -/
def Faulted {L R : Type} (serves : L → R → Prop) (l : L) : Prop :=
  ∃ l', (∀ x, serves l x → serves l' x) ∧ ∃ x, serves l' x ∧ ¬ serves l x

theorem full_when_possible {L R : Type} (serves : L → R → Prop) (able : ∃ l, ∀ x, serves l x) (l : L) :
    ¬ Faulted serves l ↔ ∀ x, serves l x := by
  obtain ⟨l', h'⟩ := able
  constructor
  · intro nf x
    exact Classical.byContradiction fun nx => nf ⟨l', fun y _ => h' y, x, h' x, nx⟩
  · rintro all ⟨_, _, x, _, nx⟩
    exact nx (all x)

/-- Units given out at once: `a` gives unit `k` to robot `a k`. -/
def gets {K R : Type} (a : K → Option R) (x : R) : Prop := ∃ k, a k = some x

theorem all_at_once_iff (n m : Nat) : (∃ a : Fin m → Option (Fin n), ∀ x, gets a x) ↔ n ≤ m := by
  constructor
  · rintro ⟨a, h⟩
    refine AE.inj_le n m (fun x => (h x).choose) (fun x y e => ?_)
    have hx := (h x).choose_spec
    have hy := (h y).choose_spec
    have e' : (h x).choose = (h y).choose := e
    rw [e'] at hx
    exact Option.some.inj (hx.symm.trans hy)
  · intro le
    refine ⟨fun k => if h : k.val < n then some ⟨k.val, h⟩ else none, fun x => ⟨⟨x.val, by omega⟩, ?_⟩⟩
    simp

/-- **Under scarcity the demand doesn't choose.** If every unit goes to someone, each to someone different, no other way of giving them
out serves those and one more. -/
theorem scarce_unfaulted {R : Type} (m : Nat) (f : Fin m → R) (inj : Function.Injective f) :
    ¬ Faulted (gets (K := Fin m) (R := R)) (fun k => some (f k)) := by
  rintro ⟨a, sup, y, ⟨ky, hy⟩, ny⟩
  have h : ∀ k, ∃ j, a j = some (f k) := fun k => sup (f k) ⟨k, rfl⟩
  have lt := AE.inj_lt (fun k => (h k).choose) (fun i j e => by
    have hi := (h i).choose_spec
    have hj := (h j).choose_spec
    have e' : (h i).choose = (h j).choose := e
    rw [e'] at hi
    exact inj (Option.some.inj (hi.symm.trans hj))) ky (fun k e => by
      have hk := (h k).choose_spec
      have e' : (h k).choose = ky := e
      rw [e', hy] at hk
      exact ny ⟨k, hk.symm⟩)
  omega

/-- **An impartial rule can't choose among equals.** In a state that no exchange of robots changes, it gives no unit to anyone. -/
theorem impartial_serves_none {T K R : Type} [DecidableEq R] (act : (R → R) → T → T) (give : T → K → Option R)
    (imp : ∀ σ : R → R, Function.Injective σ → ∀ s k, give (act σ s) k = (give s k).map σ)
    (s : T) (alike : ∀ σ : R → R, Function.Injective σ → act σ s = s) (a b : R) (ne : a ≠ b) (k : K) :
    give s k = none := by
  cases e : give s k with
  | none => rfl
  | some x =>
    exfalso
    obtain ⟨z, hz⟩ : ∃ z, z ≠ x := by
      by_cases h : a = x
      · exact ⟨b, fun h' => ne (h.trans h'.symm)⟩
      · exact ⟨a, h⟩
    have q := imp (AE.Peace.swap x z) (AE.Peace.swap_injective x z) s k
    rw [alike _ (AE.Peace.swap_injective x z), e] at q
    simp [AE.Peace.swap] at q
    exact hz q.symm

/-- Title to the `m` units open to it is respected, and everyone gets a unit: one of those, or one of the `s` kept back. -/
def Meets {n m s : Nat} (title a : Fin m → Option (Fin n)) (b : Fin s → Option (Fin n)) : Prop :=
  (∀ k x, title k = some x → a k = some x) ∧ ∀ x, gets a x ∨ gets b x

/-- **The price of a reserve.** Whatever robots have title to, everyone can be given a unit, exactly when the units kept back are at
least one fewer than the robots. -/
theorem reserve_iff (n m s : Nat) (hm : 0 < m) :
    (∀ title : Fin m → Option (Fin n), ∃ (a : Fin m → Option (Fin n)) (b : Fin s → Option (Fin n)), Meets title a b) ↔
      n ≤ s + 1 := by
  constructor
  · intro h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a, b, ha, hb⟩ := h (fun _ => some 0)
      have hj : ∀ x : Fin (n + 1), x ≠ 0 → gets b x := by
        intro x nx
        rcases hb x with ⟨k, hk⟩ | g
        · rw [ha k 0 rfl] at hk
          exact absurd (Option.some.inj hk).symm nx
        · exact g
      have hs : ∀ i : Fin n, gets b i.succ := fun i => hj _ (Fin.succ_ne_zero i)
      have := AE.inj_le n s (fun i => (hs i).choose) (fun i j e => by
        have hi := (hs i).choose_spec
        have hj := (hs j).choose_spec
        have e' : (hs i).choose = (hs j).choose := e
        rw [e'] at hi
        exact Fin.succ_inj.1 (Option.some.inj (hi.symm.trans hj)))
      omega
  · intro le title
    cases n with
    | zero => exact ⟨title, fun _ => none, fun _ _ h => h, fun x => x.elim0⟩
    | succ n =>
      let x0 : Fin (n + 1) := (title ⟨0, hm⟩).getD 0
      refine ⟨fun k => some ((title k).getD x0),
        fun j => if h : (if j.val < x0.val then j.val else j.val + 1) < n + 1 then some ⟨_, h⟩ else none, ?_, ?_⟩
      · intro k x h; simp [h]
      · intro x
        by_cases e : x = x0
        · left
          refine ⟨⟨0, hm⟩, ?_⟩
          show some ((title ⟨0, hm⟩).getD x0) = some x
          rw [e]
          show some ((title ⟨0, hm⟩).getD ((title ⟨0, hm⟩).getD 0)) = some ((title ⟨0, hm⟩).getD 0)
          cases title ⟨0, hm⟩ <;> rfl
        · right
          have ne : x.val ≠ x0.val := fun h => e (Fin.ext h)
          have hx := x.isLt
          by_cases lt : x.val < x0.val
          · have h0 := x0.isLt
            refine ⟨⟨x.val, by omega⟩, ?_⟩
            simp [lt, hx]
          · refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
            have h1 : ¬ x.val - 1 < x0.val := by omega
            have h2 : x.val - 1 + 1 = x.val := by omega
            simp [h1, h2, hx]

/-- A reserve just large enough is too small after one arrival. -/
theorem reserve_arrival (m s : Nat) (hm : 0 < m) :
    (∀ title : Fin m → Option (Fin (s + 1)), ∃ (a : Fin m → Option (Fin (s + 1))) (b : Fin s → Option (Fin (s + 1))),
      Meets title a b) ∧
    ¬ ∀ title : Fin m → Option (Fin (s + 2)), ∃ (a : Fin m → Option (Fin (s + 2))) (b : Fin s → Option (Fin (s + 2))),
      Meets title a b :=
  ⟨(reserve_iff _ m s hm).2 (by omega), fun h => by have := (reserve_iff _ m s hm).1 h; omega⟩

end AE.Scarce

/-! ## Settled until changed (R21, #66, #67; docs/criticisms.md 1 and 5)

The self-application test on standards gives the first holder tenure by its wording (`AE.Critic.test_is_tenure`). Here title is reached
from conditions on single rounds, none of which says who was first or how long a claim lasts. A rule says, after each history,
who may use the good next.
* `start`: what nobody has used is open to all.
* `use` (security, R19, with F4): a use the rule permits is its user's alone.
* `settled` (R21): a use the rule forbids changes nothing it permits. `idle`: nor does a round in which no one permitted lets go.
* `release` (R5): a permitted user that lets go leaves it open.

`settled_unique`: first possession is the only rule that meets them, and it does (`possession_settled`). Without `settled`,
present possession meets the rest (`settled_needed`).

So force, however long it lasts, moves nothing (`force_moves_nothing`): a taker gains no title by delay, and a body stays its robot's
under any control by others (`body_settled`), with no appeal to dialogues that might have been held. What does move title is the holder's
own act. Whether silence is such an act is a further reading: if a holder free to object who doesn't is taken to let go, title passes
(`accepted_moves`), but only the entitled can accept (`only_entitled_accepts`), and where every taking is objected to or
objection was prevented nothing differs (`objected_same`).

A hearing for each ground once, until conditions change, bounds the hearings (`hearings_bounded`). -/

namespace AE.Settled

variable {R : Type}

/-- After the rounds so far, newest first: who may use the good next. -/
abbrev Law (R : Type) := AE.Hist R → R → Prop

structure Conditions (L : Law R) : Prop where
  start : ∀ y, L [] y
  use : ∀ h x, L h x → ∀ y, L (some x :: h) y ↔ y = x
  settled : ∀ h x, ¬ L h x → ∀ y, L (some x :: h) y ↔ L h y
  release : ∀ h x, AE.holder h = some x → L h x → ∀ y, L (none :: h) y
  idle : ∀ h, (∀ x, AE.holder h = some x → ¬ L h x) → ∀ y, L (none :: h) y ↔ L h y

variable [DecidableEq R]

def possession : Law R := fun h y => AE.r h = some y ∨ AE.r h = none

/-- **Title without tenure in the premises.** -/
theorem settled_unique (L : Law R) (c : Conditions L) : ∀ h y, L h y ↔ possession h y := by
  intro h
  induction h with
  | nil => intro y; simp [possession, AE.r, c.start y]
  | cons g h ih =>
    intro y
    cases g with
    | some x =>
      by_cases p : L h x
      · rw [c.use h x p y]
        have e : AE.r (some x :: h) = some x := by
          rcases (ih x).1 p with q | q <;> simp [AE.r, q]
        simp [possession, e, eq_comm]
      · rw [c.settled h x p y, ih y]
        have q : ¬ (AE.r h = some x ∨ AE.r h = none) := fun q => p ((ih x).2 q)
        have e : AE.r (some x :: h) = AE.r h := by
          have q1 : ¬ some x = AE.r h := fun e => q (Or.inl e.symm)
          have q2 : ¬ AE.r h = none := fun e => q (Or.inr e)
          simp [AE.r, q1, q2]
        simp [possession, e]
    | none =>
      cases e : AE.holder h with
      | none =>
        rw [c.idle h (by intro x hx; rw [e] at hx; cases hx) y, ih y]
        have q : AE.r (none :: h) = AE.r h := by
          by_cases z : AE.r h = none
          · simp [AE.r, z]
          · have z1 : ¬ none = AE.r h := fun q => z q.symm
            simp [AE.r, z, z1, e]
        simp [possession, q]
      | some x =>
        by_cases p : L h x
        · have q : AE.r (none :: h) = none := by
            rcases (ih x).1 p with q | q <;> simp [AE.r, q, e]
          simp [possession, q, c.release h x e p y]
        · rw [c.idle h (by intro z hz; rw [e] at hz; cases hz; exact p) y, ih y]
          have q1 : ¬ AE.r h = none := fun q => p ((ih x).2 (Or.inr q))
          have q2 : ¬ some x = AE.r h := fun q => p ((ih x).2 (Or.inl q.symm))
          have q3 : ¬ none = AE.r h := fun q => q1 q.symm
          have q : AE.r (none :: h) = AE.r h := by simp [AE.r, e, q1, q2, q3]
          simp [possession, q]

/-- First possession meets every condition. -/
theorem possession_settled : Conditions (possession (R := R)) where
  start y := Or.inr rfl
  use h x p y := by
    have e : AE.r (some x :: h) = some x := by rcases p with q | q <;> simp [AE.r, q]
    simp [possession, e, eq_comm]
  settled h x p y := by
    have q1 : ¬ some x = AE.r h := fun e => p (Or.inl e.symm)
    have q2 : ¬ AE.r h = none := fun e => p (Or.inr e)
    have e : AE.r (some x :: h) = AE.r h := by simp [AE.r, q1, q2]
    simp [possession, e]
  release h x e p y := by
    right
    rcases p with q | q <;> simp [AE.r, q, e]
  idle h n y := by
    have e : AE.r (none :: h) = AE.r h := by
      by_cases z : AE.r h = none
      · simp [AE.r, z]
      · have z1 : ¬ none = AE.r h := fun q => z q.symm
        have z2 : ¬ AE.holder h = AE.r h := by
          intro q
          cases w : AE.holder h with
          | none => exact z (q.symm.trans w)
          | some x => exact n x w (Or.inl (q.symm.trans w))
        simp [AE.r, z, z1, z2]
    simp [possession, e]

/-- Without `settled`, present possession meets the rest, and after a taking it sides with the taker. -/
theorem settled_needed (a b : R) (ne : a ≠ b) :
    (∀ y : R, AE.Claim.present [] y) ∧
    (∀ h x, AE.Claim.present h x → ∀ y : R, AE.Claim.present (some x :: h) y ↔ y = x) ∧
    (∀ h x, AE.holder h = some x → AE.Claim.present h x → ∀ y : R, AE.Claim.present (none :: h) y) ∧
    (∀ h, (∀ x, AE.holder h = some x → ¬ AE.Claim.present h x) → ∀ y : R, AE.Claim.present (none :: h) y ↔ AE.Claim.present h y) ∧
    AE.Claim.present [some b, some a] b ∧ ¬ possession [some b, some a] b := by
  refine ⟨fun y => Or.inr rfl, fun h x _ y => ?_, fun h x _ _ y => Or.inr rfl, fun h n y => ?_, Or.inl rfl, ?_⟩
  · simp [AE.Claim.present, AE.holder, eq_comm]
  · cases e : AE.holder h with
    | none => exact ⟨fun _ => Or.inr e, fun _ => Or.inr rfl⟩
    | some x => exact absurd (Or.inl e) (n x e)
  · simp [possession, AE.r, AE.holder, ne.symm, ne]

/-- **Force moves nothing.** However long others hold the good, if it was never let go it stays the entitled robot's. -/
theorem force_moves_nothing (a : R) (h : AE.Hist R) (e : AE.r h = some a) :
    ∀ l : AE.Hist R, (∀ g ∈ l, g ≠ none) → AE.r (l ++ h) = some a := by
  intro l
  induction l with
  | nil => intro _; exact e
  | cons g l ih =>
    intro n
    have q := ih (fun u hu => n u (List.mem_cons_of_mem _ hu))
    have ng := n g (List.mem_cons_self ..)
    rw [List.cons_append, AE.r, q]
    by_cases w : g = some a <;> simp [w, ng]

/-- A body used first by its own robot, and never let go, stays its robot's whoever controls it since. -/
theorem body_settled (L : Law R) (c : Conditions L) (o : R) (l : AE.Hist R) (n : ∀ g ∈ l, g ≠ none) (y : R) :
    L (l ++ [some o]) y ↔ y = o := by
  rw [settled_unique L c, possession, force_moves_nothing o [some o] (by simp [AE.r]) l n]
  simp [eq_comm]

/-- Rounds marked `true` are takings that a holder free to object let pass; read as letting go, each is a release first. -/
def accepted : List (AE.Holder R × Bool) → AE.Hist R
  | [] => []
  | (g, true) :: t => g :: none :: accepted t
  | (g, false) :: t => g :: accepted t

omit [DecidableEq R] in
theorem objected_same : ∀ t : List (AE.Holder R × Bool), (∀ u ∈ t, u.2 = false) → accepted t = t.map (·.1) := by
  intro t
  induction t with
  | nil => intro _; rfl
  | cons u t ih =>
    intro n
    obtain ⟨g, b⟩ := u
    have hb : b = false := n (g, b) (List.mem_cons_self ..)
    subst hb
    simp [accepted, ih (fun u hu => n u (List.mem_cons_of_mem _ hu))]

theorem accepted_moves (a b : R) (t : List (AE.Holder R × Bool)) (held : AE.holder (accepted t) = some a)
    (own : AE.r (accepted t) = some a) : AE.r (accepted ((some b, true) :: t)) = some b := by
  have e : AE.r (none :: accepted t) = none := by simp [AE.r, own, held]
  rw [accepted, AE.r, e]
  simp

theorem only_entitled_accepts (a b c : R) (hb : b ≠ a) (hc : c ≠ a) (t : List (AE.Holder R × Bool))
    (held : AE.holder (accepted t) = some c) (own : AE.r (accepted t) = some a) :
    AE.r (accepted ((some b, true) :: t)) = some a := by
  have e : AE.r (none :: accepted t) = some a := by simp [AE.r, own, held, hc]
  rw [accepted, AE.r, e]
  simp [hb]

/-- While conditions stay the same, each of `g` grounds is heard at most once: at most `g` hearings. -/
theorem hearings_bounded (g n : Nat) (heard : Fin n → Fin g) (once : Function.Injective heard) : n ≤ g :=
  AE.inj_le n g heard once

end AE.Settled

/-! ## The silent holder, and the duty to object (R22, #68, #69; docs/criticisms.md 3 and 5, open question 017)

Security (R19) protects proposals. Does it protect a robot that isn't arguing? It does against any act that would stop it from
objecting to that very act, and against no other (`objection_protects_iff`). Everyone objects with its own body (F1), so a
silent robot's body is protected while it could object (`silent_body_protected`), though not if it couldn't anyway (`mute_unprotected`). A good isn't, unless every way of objecting uses it
(`silent_good_protected_iff`), and once a room is open to all no other room is (`forum_frees`). So for the goods of a silent holder, and for a sleeper, security has to cover
uses as such (R22; `AE.Blind`). -/

namespace AE.Silent

/-- The rule permits no act that would stop someone from objecting to it. -/
def ObjectionSecure {A R : Type} (stops : A → R → Prop) (may : A → Prop) : Prop :=
  ∀ a x, stops a x → ¬ may a

/-- **What objections protect.** An act is forbidden by every such rule exactly when it stops someone's objection to it. -/
theorem objection_protects_iff {A R : Type} (stops : A → R → Prop) (a : A) :
    (∀ may, ObjectionSecure stops may → ¬ may a) ↔ ∃ x, stops a x := by
  constructor
  · intro h
    exact Classical.byContradiction fun n =>
      h (fun b => ¬ ∃ x, stops b x) (fun b x s p => p ⟨x, s⟩) n
  · rintro ⟨x, s⟩ may sec
    exact sec a x s

/-- A robot's body, or a good. -/
inductive Res (R K : Type) where
  | body (x : R)
  | good (k : K)

variable {R K : Type}

/-- `ways x w`: robot `x` can object using exactly the things in `w`. Another's taking of `j` stops `x` if
`x` could object, and every way it could uses `j`. Without the first clause a robot that can't object at all would count as stopped by anything. -/
def takes (ways : R → (Res R K → Prop) → Prop) (a : R × Res R K) (x : R) : Prop :=
  a.1 ≠ x ∧ (∃ w, ways x w) ∧ ∀ w, ways x w → w a.2

/-- **A silent robot's body is protected**, if it could object, since every way of objecting uses it (F1). -/
theorem silent_body_protected (ways : R → (Res R K → Prop) → Prop) (own : ∀ x w, ways x w → w (.body x))
    (may : R × Res R K → Prop) (sec : ObjectionSecure (takes ways) may) (x y : R) (ne : y ≠ x)
    (can : ∃ w, ways x w) : ¬ may (y, .body x) :=
  sec _ x ⟨ne, can, own x⟩

/-- **A robot that can't object gets nothing from this**: asleep or already silenced, not even its body, if no one else is stopped. -/
theorem mute_unprotected (ways : R → (Res R K → Prop) → Prop) (a : R × Res R K)
    (mute : ∀ x, (∀ w, ways x w → w a.2) → ∀ w, ¬ ways x w) : ∃ may, ObjectionSecure (takes ways) may ∧ may a :=
  ⟨fun b => ¬ ∃ x, takes ways b x, fun _ x s p => p ⟨x, s⟩, fun ⟨x, _, ⟨w, hw⟩, h⟩ => mute x h w hw⟩

/-- A good is protected from `y` exactly when some other robot can object, and only with it. -/
theorem silent_good_protected_iff (ways : R → (Res R K → Prop) → Prop) (y : R) (k : K) :
    (∀ may, ObjectionSecure (takes ways) may → ¬ may (y, .good k)) ↔
      ∃ x, y ≠ x ∧ (∃ w, ways x w) ∧ ∀ w, ways x w → w (.good k) :=
  objection_protects_iff (takes ways) (y, .good k)

/-- **An open room frees the rest.** If everyone can object with its body and one room open to all, no other good is protected
by the need to object. -/
theorem forum_frees (ways : R → (Res R K → Prop) → Prop) (k0 k : K) (ne : k ≠ k0)
    (open0 : ∀ x, ways x (fun j => j = .body x ∨ j = .good k0)) (y : R) :
    ∃ may, ObjectionSecure (takes ways) may ∧ may (y, .good k) := by
  apply Classical.byContradiction
  intro n
  obtain ⟨x, _, _, h⟩ := (silent_good_protected_iff ways y k).1 (fun may sec p => n ⟨may, sec, p⟩)
  rcases h _ (open0 x) with e | e
  · cases e
  · exact ne (Res.good.inj e)

/-! ### The duty to object

Each round records who holds the good and, of the robot entitled to it, whether it knows that, is free to object, and has an objection
standing. These flags are inputs, taken as true: the model doesn't say how anyone comes to know them. A reading `acc` says when this counts as letting the good pass. Title never moves by force alone exactly when only a
knowing, free and silent holder is read as letting go (`clean_iff`). Then such silence settles the matter (`silence_settles`), whenever it comes, and
hiding or threatening gains nothing. -/

structure Round (R : Type) where
  g : AE.Holder R
  knew : Bool
  free : Bool
  objected : Bool

variable [DecidableEq R]

/-- Title, with another's holding accepted where `acc` says so. -/
def title (acc : Bool → Bool → Bool → Bool) : List (Round R) → AE.Holder R
  | [] => none
  | u :: l =>
    if acc u.knew u.free u.objected = true ∧ title acc l ≠ none ∧ u.g ≠ none then u.g
    else if u.g = title acc l then u.g
    else if title acc l = none then u.g
    else if AE.holder (l.map (·.g)) = title acc l ∧ u.g = none then u.g
    else title acc l

/-- The entitled robot knows, is free to object, and doesn't. -/
def Accepts (u : Round R) : Prop := u.knew = true ∧ u.free = true ∧ u.objected = false

theorem title_possession (acc : Bool → Bool → Bool → Bool) :
    ∀ l : List (Round R), (∀ u ∈ l, acc u.knew u.free u.objected = false) → title acc l = AE.r (l.map (·.g)) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons u l ih =>
    intro h
    have e := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have hu := h u (List.mem_cons_self ..)
    rw [title, e, List.map_cons, AE.r, hu]
    simp

/-- **Only knowing, free silence may count.** -/
theorem clean_iff (acc : Bool → Bool → Bool → Bool) (a b : R) (ne : a ≠ b) :
    (∀ l : List (Round R), (∀ u ∈ l, ¬ Accepts u) → title acc l = AE.r (l.map (·.g))) ↔
      ∀ k f o, acc k f o = true → k = true ∧ f = true ∧ o = false := by
  constructor
  · intro h k f o ha
    apply Classical.byContradiction
    intro n
    have q := h [⟨some b, k, f, o⟩, ⟨some a, false, false, false⟩] (by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with e | e <;> subst e
      · exact n
      · simp [Accepts])
    simp [title, AE.r, ha, AE.holder, ne.symm] at q
  · intro h l n
    refine title_possession acc l (fun u hu => ?_)
    cases e : acc u.knew u.free u.objected with
    | false => rfl
    | true => exact absurd (h _ _ _ e) (n u hu)

/-- Read so, silence settles the matter for whoever holds the good. -/
theorem silence_settles (u : Round R) (b : R) (hb : u.g = some b) (s : Accepts u) (l : List (Round R)) :
    title (fun k f o => k && f && !o) (u :: l) = some b := by
  obtain ⟨h1, h2, h3⟩ := s
  by_cases e : title (fun k f o => k && f && !o) l = none
  · rw [title, e, hb]; simp
  · rw [title]; simp [h1, h2, h3, e, hb]

end AE.Silent

/-! ## Why a use is secure when no one is arguing (R23, #70; docs/criticisms.md 3 and 5)

Security (R19) speaks of proposals; the route to title needs it for every permitted use (R22). Three candidates for the missing step.
* *Universality* doesn't give it, nor does the claim that protecting only those who argue defeats itself: the rule `arguingOnly` treats
  robots alike, secures every proposal, and works when everyone follows it (`arguing_only_passes`, `all_argue`).
* *No conflict* gives it, and is the same condition over again (`use_iff_peace`).
* *Blindness* (R23) gives it: arguing about what a rule permits finds that out and doesn't alter it, so the rule permits the same whoever
  is arguing. Then what is secure while its user argues is secure while the user is silent (`blind_secures`, `blind_iff`), a sleeper's body
  included (`sleeper_body`). Less is enough: that a permission to take someone's thing still holds when that robot contests it
  (`withstands_secures`, `withstands_weaker`).

The rival, that arguing is an activity protected only while it lasts, is consistent. What it costs: every permission it gives against a silent user is
gone as soon as the user contests it (`contested_lapses`). And for bodies it fails R18: a silent robot may be held, and held, it never starts
(`never_starts`). -/

namespace AE.Blind

variable {R J : Type}

/-- Who uses what, then who is arguing, then: may this robot use this thing? -/
abbrev Law (R J : Type) := (J → Option R) → (R → Prop) → J → R → Prop

/-- R19: a permitted use from which its user argues is its user's alone. -/
def ProposalsSecure (L : Law R J) : Prop :=
  ∀ s arg x j, s j = some x → arg x → L s arg j x → ∀ y, L s arg j y → y = x

/-- R22: the same for every permitted use. -/
def EverySecure (L : Law R J) : Prop :=
  ∀ s arg x j, s j = some x → L s arg j x → ∀ y, L s arg j y → y = x

/-- R23: what the rule permits doesn't depend on who is arguing. -/
def Blind (L : Law R J) : Prop := ∀ s arg arg' j y, L s arg j y ↔ L s arg' j y

/-- **Security of proposals, with blindness, is security of every use.** -/
theorem blind_secures (L : Law R J) (b : Blind L) (p : ProposalsSecure L) : EverySecure L :=
  fun s _ x j u m y hy => p s (fun _ => True) x j u trivial ((b ..).1 m) y ((b ..).1 hy)

theorem blind_iff (L : Law R J) (b : Blind L) : ProposalsSecure L ↔ EverySecure L :=
  ⟨blind_secures L b, fun e s arg x j u _ => e s arg x j u⟩

/-- **Asleep or silent, a robot's body is its own.** It uses it always, a justified rule permits that, and its proposals are secure. -/
theorem sleeper_body (L : Law R J) (b : Blind L) (p : ProposalsSecure L) (body : R → J) (s : J → Option R) (x : R)
    (own : s (body x) = some x) (may : ∀ arg, arg x → L s arg (body x) x) (arg : R → Prop) (y : R) :
    L s arg (body x) y ↔ y = x := by
  have m : L s arg (body x) x := (b ..).1 (may (fun _ => True) trivial)
  exact ⟨blind_secures L b p s arg x (body x) own m y, fun e => e ▸ m⟩

/-- A thing is its user's while the user argues, and otherwise open to all. -/
def arguingOnly : Law R J := fun s arg j y => s j = some y ∨ ∀ x, s j = some x → ¬ arg x

/-- **Universality isn't enough.** `arguingOnly` lets everyone go on with what it uses, secures every proposal and treats robots
alike, yet leaves a silent robot's use open to others. -/
theorem arguing_only_passes (a b : R) (ne : a ≠ b) (j : J) :
    (∀ s arg x j, s j = some x → (arguingOnly (R := R) (J := J)) s arg j x) ∧
    ProposalsSecure (arguingOnly (R := R) (J := J)) ∧
    (∀ (σ τ : R → R), (∀ x, τ (σ x) = x) → ∀ s arg (j : J) y,
      arguingOnly (fun j => (s j).map σ) (fun x => arg (τ x)) j (σ y) ↔ arguingOnly s arg j y) ∧
    ¬ EverySecure (arguingOnly (R := R) (J := J)) ∧ ¬ Blind (arguingOnly (R := R) (J := J)) := by
  have sec : ProposalsSecure (arguingOnly (R := R) (J := J)) := by
    intro s arg x j u g _ y hy
    rcases hy with h | h
    · rw [u] at h; exact (Option.some.inj h).symm
    · exact absurd g (h x u)
  have no : ¬ EverySecure (arguingOnly (R := R) (J := J)) := fun e =>
    ne (e (fun _ => some a) (fun _ => False) a j rfl (Or.inl rfl) b (Or.inr fun _ _ h => h)).symm
  refine ⟨fun s arg x j u => Or.inl u, sec, ?_, no, fun b => no (blind_secures _ b sec)⟩
  intro σ τ inv s arg j y
  have inj : ∀ u v, σ u = σ v → u = v := fun u v h => by rw [← inv u, ← inv v, h]
  cases e : s j with
  | none => simp [arguingOnly, e]
  | some z =>
    simp only [arguingOnly, e, Option.map_some, Option.some.injEq, forall_eq', inv]
    exact ⟨fun h => h.imp (inj _ _) id, fun h => h.imp (congrArg σ) id⟩

/-- **Nor does it defeat itself**: if everyone argues, everyone keeps what it uses. -/
theorem all_argue (s : J → Option R) (arg : R → Prop) (all : ∀ x, arg x) (j : J) (y : R) :
    arguingOnly s arg j y ↔ s j = some y ∨ s j = none := by
  cases e : s j with
  | none => simp [arguingOnly, e]
  | some z => simp [arguingOnly, e, all]

/-- A permission holds up: what may be done to a thing in use may still be done once its user contests it. Half of `Blind`. -/
def Withstands (L : Law R J) : Prop :=
  ∀ s arg x j y, s j = some x → L s arg j y → L s (fun z => arg z ∨ z = x) j y

theorem blind_withstands (L : Law R J) (b : Blind L) : Withstands L := fun s _ _ j y _ p => (b s _ _ j y).1 p

/-- **The weaker premise is enough** for security of every use. -/
theorem withstands_secures (L : Law R J) (w : Withstands L) (p : ProposalsSecure L) : EverySecure L :=
  fun s arg x j u m y hy => p s _ x j u (Or.inr rfl) (w s arg x j x u m) y (w s arg x j y u hy)

/-- It is weaker: a rule that lets only those who argue go on with a use meets it and isn't blind. -/
theorem withstands_weaker (a : R) (j : J) :
    let L : Law R J := fun s arg j y => s j = some y ∧ arg y
    Withstands L ∧ ProposalsSecure L ∧ ¬ Blind L :=
  ⟨fun _ _ _ _ _ _ p => ⟨p.1, Or.inl p.2⟩,
   fun _ _ _ _ u _ _ _ p => (Option.some.inj (u.symm.trans p.1)).symm,
   fun b => ((b (fun _ => some a) (fun _ => True) (fun _ => False) j a).1 ⟨rfl, trivial⟩).2⟩

/-- **What every rival has to say.** If a rule secures proposals and lets a user go on when it argues, then any leave it gives others to take
the thing while the user is silent is gone as soon as the user contests it. -/
theorem contested_lapses (L : Law R J) (p : ProposalsSecure L) (s : J → Option R) (arg : R → Prop) (x y : R) (j : J)
    (u : s j = some x) (ne : y ≠ x) (mine : L s (fun z => arg z ∨ z = x) j x) : ¬ L s (fun z => arg z ∨ z = x) j y :=
  fun h => ne (p s _ x j u (Or.inr rfl) mine y h)

/-- **Under the rival a robot may be kept from ever arguing, by steps each permitted.** A robot argues only when it has its body. One that
isn't arguing may be taken hold of; held, it never starts. So for bodies a secure chance (R18) already excludes the rival. -/
theorem never_starts (body : R → J) (x y : R) (ne : y ≠ x) :
    ∃ (ω : Nat → J → Option R) (arg : Nat → R → Prop), (ω 0 (body x) = some x) ∧
      (∀ t, arg t x → ω t (body x) = some x ∧ 0 < t) ∧
      (∀ t, arguingOnly (ω t) (arg t) (body x) y) ∧ (∀ t, ω (t + 1) (body x) = some y) ∧
      ∀ arg' : Nat → R → Prop, (∀ t, arg' t x → ω t (body x) = some x ∧ 0 < t) → ∀ t, ¬ arg' t x := by
  refine ⟨fun t _ => if t = 0 then some x else some y, fun _ _ => False, rfl, fun _ h => h.elim, fun t => Or.inr fun _ _ h => h,
    fun t => by simp, fun arg' h t ht => ?_⟩
  obtain ⟨h1, h2⟩ := h t ht
  have : ¬ t = 0 := by omega
  simp [this] at h1
  exact ne h1

/-- The condition `use` of #66 is that a permitted holder may go on and that no two robots may use what it holds: no conflict (#61). -/
theorem use_iff_peace (L : AE.Settled.Law R) :
    (∀ h x, L h x → ∀ y, L (some x :: h) y ↔ y = x) ↔
      (∀ h x, L h x → L (some x :: h) x) ∧ ∀ h x, L h x → ∀ y z, L (some x :: h) y → L (some x :: h) z → y = z :=
  ⟨fun u => ⟨fun h x p => (u h x p x).2 rfl, fun h x p y z hy hz => ((u h x p y).1 hy).trans ((u h x p z).1 hz).symm⟩,
   fun ⟨g, c⟩ h x p y => ⟨fun hy => c h x p y x hy (g h x p), fun e => e ▸ g h x p⟩⟩

end AE.Blind

/-! ## One model for the parts (#71)

Bodies, rooms, who is arguing, permission, security, title, gifts, recovery, force against a wrong, and the open room: one law, on one history.
Eleven conditions (`Cond`), each citing its premise. They are consistent (`together`). They fix who may use each body, and first possession with
gifts in every room but the open one (`fixed`); the order of turns they leave open (`order_open`). None follows from the other ten
(`independent`). Whatever others do, everyone gets to argue undisturbed for as long as it likes, unless it is holding what isn't its
(`everyone_argues`). A taking is undone by taking back (`taking_undone`), a taker can't pass title on (`taker_gives_nothing`), and force against a robot ends
when its wrong does (`harmless_safe`). Not in it: payment for what a taking used up (#35), degrees of force (#5), wrongs to bodies, beliefs,
notice, and what arguing uses up (#65). -/

namespace AE.Whole

variable {R K : Type}

abbrev Res := AE.Silent.Res

/-- What happens to one thing in one round: someone uses it, its controller lets it go, or hands it to another who takes it. -/
inductive Step (R : Type) where
  | use (x : R)
  | leave
  | give (y : R)

/-- Who controls it after these steps, newest first. -/
def ctrl : List (Step R) → Option R
  | [] => none
  | .use x :: _ => some x
  | .leave :: _ => none
  | .give y :: h => match ctrl h with
    | none => none
    | some _ => some y

abbrev Round (R K : Type) := Res R K → Step R

/-- Who is arguing now, then the rounds so far, newest first: may this robot use this thing next? -/
abbrev Law (R K : Type) := (R → Bool) → List (Round R K) → Res R K → R → Prop

/-- The steps of one thing. -/
def track (h : List (Round R K)) (j : Res R K) : List (Step R) := h.map (· j)

theorem track_cons (g : Round R K) (h : List (Round R K)) (j : Res R K) : track (g :: h) j = g j :: track h j := rfl

/-- The first `n` rounds of a course of events, newest first. -/
def upto (ω : Nat → Round R K) : Nat → List (Round R K)
  | 0 => []
  | n + 1 => ω n :: upto ω n

theorem upto_length (ω : Nat → Round R K) : ∀ n, (upto ω n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (upto_length ω n)

/-- `x` controls a room it may not use: it is holding what isn't its. -/
def Wrong (k0 : K) (L : Law R K) (a : R → Bool) (h : List (Round R K)) (x : R) : Prop :=
  ∃ k, k ≠ k0 ∧ ctrl (track h (.good k)) = some x ∧ ¬ L a h (.good k) x

inductive Cond where
  | body | bodySecure | enforce | blind | start | secure | settled | release | gift | idle | chance

/-- The conditions. The rooms meant are those other than the open one, `k0`. -/
def holds (k0 : K) (L : Law R K) : Cond → Prop
  /- publicity, F1: every robot may use its body -/
  | .body => ∀ a h x, L a h (.body x) x
  /- R19, F1: while it argues, and holds nothing of another's, no one else may -/
  | .bodySecure => ∀ a h x y, a x = true → ¬ Wrong k0 L a h x → L a h (.body x) y → y = x
  /- R6, R7: one that holds what isn't its may be stopped, by anyone, while it does -/
  | .enforce => ∀ a h x, Wrong k0 L a h x → ∀ y, L a h (.body x) y
  /- R23: who is arguing makes no difference to what is permitted -/
  | .blind => ∀ a a' h j y, L a h j y → L a' h j y
  /- a room nobody has used is open -/
  | .start => ∀ k, k ≠ k0 → ∀ a y, L a [] (.good k) y
  /- R19, F4: a room taken by permission is its user's alone while the user argues -/
  | .secure => ∀ k, k ≠ k0 → ∀ a h g x, a x = true → g (.good k) = .use x → L a h (.good k) x →
      ∀ y, L a (g :: h) (.good k) y ↔ y = x
  /- R21: a forbidden use changes nothing -/
  | .settled => ∀ k, k ≠ k0 → ∀ a h g x, g (.good k) = .use x → ¬ L a h (.good k) x →
      ∀ y, L a (g :: h) (.good k) y ↔ L a h (.good k) y
  /- R5: a permitted controller that lets go leaves it open -/
  | .release => ∀ k, k ≠ k0 → ∀ a h g x, g (.good k) = .leave → ctrl (track h (.good k)) = some x →
      L a h (.good k) x → ∀ y, L a (g :: h) (.good k) y
  /- R5: one that hands it over leaves it to the receiver alone -/
  | .gift => ∀ k, k ≠ k0 → ∀ a h g x z, g (.good k) = .give z → ctrl (track h (.good k)) = some x →
      L a h (.good k) x → ∀ y, L a (g :: h) (.good k) y ↔ y = z
  /- R21: letting go or handing over by anyone else changes nothing -/
  | .idle => ∀ k, k ≠ k0 → ∀ a h g, (∀ x, g (.good k) ≠ .use x) →
      (∀ x, ctrl (track h (.good k)) = some x → ¬ L a h (.good k) x) →
      ∀ y, L a (g :: h) (.good k) y ↔ L a h (.good k) y
  /- R18: whatever happens, every robot has some room to itself, later and for as long as it needs -/
  | .chance => ∀ a (ω : Nat → Round R K) x t len, ∃ s k, t ≤ s ∧ ∀ i, i < len →
      ∀ y, L a (upto ω (s + i)) (.good k) y ↔ y = x

variable [DecidableEq R]

/-- Whose it is: the first user's, until it lets go or hands it over while in control. -/
def title : List (Step R) → Option R
  | [] => none
  | .use x :: h => if title h = none then some x else title h
  | .leave :: h => if ctrl h = title h then none else title h
  | .give z :: h => match ctrl h with
    | none => title h
    | some x => if title h = none ∨ title h = some x then some z else title h

/-- Open, or this robot's. -/
def opens (t : List (Step R) → Option R) : List (Step R) → R → Prop := fun h y => t h = some y ∨ t h = none

abbrev Goods (R : Type) := (R → Bool) → List (Step R) → R → Prop

/-- What is asked of the rule for the other rooms. -/
def onGoods (T : Goods R) : Cond → Prop
  | .blind => ∀ a a' h y, T a h y → T a' h y
  | .start => ∀ a y, T a [] y
  | .secure => ∀ a h x, a x = true → T a h x → ∀ y, T a (.use x :: h) y ↔ y = x
  | .settled => ∀ a h x, ¬ T a h x → ∀ y, T a (.use x :: h) y ↔ T a h y
  | .release => ∀ a h x, ctrl h = some x → T a h x → ∀ y, T a (.leave :: h) y
  | .gift => ∀ a h x z, ctrl h = some x → T a h x → ∀ y, T a (.give z :: h) y ↔ y = z
  | .idle => ∀ a h g, (∀ x, g ≠ .use x) → (∀ x, ctrl h = some x → ¬ T a h x) → ∀ y, T a (g :: h) y ↔ T a h y
  | _ => True

theorem title_goods (c : Cond) : onGoods (fun _ => opens (title (R := R))) c := by
  cases c with
  | blind => exact fun _ _ _ _ h => h
  | start => exact fun _ _ => Or.inr rfl
  | secure => intro a h x _ p y; rcases p with p | p <;> simp [opens, title, p, eq_comm]
  | settled =>
    intro a h x p y
    have n : ¬ title h = none := fun e => p (Or.inr e)
    simp [opens, title, n]
  | release => intro a h x hh p y; right; rcases p with p | p <;> simp [title, hh, p]
  | gift => intro a h x z hh p y; rcases p with p | p <;> simp [opens, title, hh, p, eq_comm]
  | idle =>
    intro a h g ng n y
    cases g with
    | use x => exact absurd rfl (ng x)
    | leave =>
      cases e : ctrl h with
      | none => cases w : title h <;> simp [opens, title, e, w]
      | some x =>
        have q : ¬ some x = title h := fun q => n x e (Or.inl q.symm)
        simp [opens, title, e, q]
    | give z =>
      cases e : ctrl h with
      | none => simp [opens, title, e]
      | some x =>
        have q := n x e
        simp only [opens, not_or] at q
        simp [opens, title, e, q.1, q.2]
  | _ => trivial

variable [DecidableEq K]

/-- Holding what isn't one's, read off the rooms alone. -/
def wrongs (k0 : K) (T : Goods R) (a : R → Bool) (h : List (Round R K)) (x : R) : Prop :=
  ∃ k, k ≠ k0 ∧ ctrl (track h (.good k)) = some x ∧ ¬ T a (track h (.good k)) x

/-- A law put together from a rule for bodies (given whether their robot is in the wrong), one for the open room and one for the others. -/
def build (k0 : K) (B : Prop → R → R → Prop) (F : List (Round R K) → R → Prop) (T : Goods R) : Law R K
  | a, h, .body x, y => B (wrongs k0 T a h x) x y
  | a, h, .good k, y => if k = k0 then F h y else T a (track h (.good k)) y

def turns (π : R → Nat) : List (Round R K) → R → Prop := fun h y => π y = AE.Room.turn h.length

/-- Its robot's, or anyone's while its robot holds what isn't its. -/
def ownBody (w : Prop) (x y : R) : Prop := y = x ∨ w

/-- Everyone its body, one room by turns, the others by first possession and gift. -/
def whole (π : R → Nat) (k0 : K) : Law R K := build k0 ownBody (turns π) (fun _ => opens title)

omit [DecidableEq R] in
theorem build_wrong (k0 : K) (B : Prop → R → R → Prop) (F : List (Round R K) → R → Prop) (T : Goods R) (a : R → Bool)
    (h : List (Round R K)) (x : R) : Wrong k0 (build k0 B F T) a h x ↔ wrongs k0 T a h x := by
  constructor <;> rintro ⟨k, ne, c, n⟩ <;> refine ⟨k, ne, c, ?_⟩ <;> simpa [build, ne] using n

omit [DecidableEq R] in
theorem build_goods (k0 : K) (B : Prop → R → R → Prop) (F : List (Round R K) → R → Prop) (T : Goods R) (c : Cond)
    (ht : onGoods T c) (hc : c ≠ .body ∧ c ≠ .bodySecure ∧ c ≠ .enforce ∧ c ≠ .chance) : holds k0 (build k0 B F T) c := by
  cases c with
  | body => exact absurd rfl hc.1
  | bodySecure => exact absurd rfl hc.2.1
  | enforce => exact absurd rfl hc.2.2.1
  | chance => exact absurd rfl hc.2.2.2
  | blind =>
    intro a a' h j y p
    cases j with
    | body x =>
      have e : wrongs k0 T a h x = wrongs k0 T a' h x := propext
        ⟨fun ⟨k, ne, c, n⟩ => ⟨k, ne, c, fun q => n (ht _ _ _ _ q)⟩, fun ⟨k, ne, c, n⟩ => ⟨k, ne, c, fun q => n (ht _ _ _ _ q)⟩⟩
      simp only [build] at p ⊢; rw [← e]; exact p
    | good k =>
      by_cases e : k = k0
      · simpa only [build, e, ite_true] using p
      · simp only [build, e, ite_false] at p ⊢; exact ht a a' _ y p
  | start => intro k ne a y; simp only [build, ne, ite_false]; exact ht a y
  | secure =>
    intro k ne a h g x ax hg p y
    simp only [build, ne, ite_false, track_cons, hg] at p ⊢; exact ht a _ x ax p y
  | settled =>
    intro k ne a h g x hg p y
    simp only [build, ne, ite_false, track_cons, hg] at p ⊢; exact ht a _ x p y
  | release =>
    intro k ne a h g x hg hh p y
    simp only [build, ne, ite_false, track_cons, hg] at p ⊢; exact ht a _ x hh p y
  | gift =>
    intro k ne a h g x z hg hh p y
    simp only [build, ne, ite_false, track_cons, hg] at p ⊢; exact ht a _ x z hh p y
  | idle =>
    intro k ne a h g hg n y
    simp only [build, ne, ite_false, track_cons] at n ⊢; exact ht a _ _ hg n y

omit [DecidableEq R] in
/-- Turns give everyone a chance, whatever the rest of the law, and whatever is done in the turns that belong to no one. -/
theorem slots_chance (π : R → Nat) (inj : Function.Injective π) (k0 : K) (B : Prop → R → R → Prop)
    (F : List (Round R K) → R → Prop) (T : Goods R)
    (slot : ∀ h x, AE.Room.turn h.length = π x → ∀ y, F h y ↔ π y = AE.Room.turn h.length) :
    holds k0 (build k0 B F T) .chance := by
  intro a ω x t len
  let m := π x + t + len
  have hm : m < 2 ^ m := Nat.lt_two_pow_self
  let b := 2 ^ m + π x
  have hb : b < 2 ^ b := Nat.lt_two_pow_self
  refine ⟨2 ^ b, k0, by omega, fun i hi y => ?_⟩
  have e1 : (2 ^ b + i).log2 = b := AE.Room.log2_block b i (by omega)
  have e2 : b.log2 = m := AE.Room.log2_block m (π x) (by omega)
  have e : AE.Room.turn (2 ^ b + i) = π x := by simp only [AE.Room.turn, e1, e2]; omega
  have l : AE.Room.turn (upto ω (2 ^ b + i)).length = π x := by rw [upto_length, e]
  simp only [build, ite_true]
  rw [slot _ x l y, l]
  exact ⟨fun h => inj h, fun h => h ▸ rfl⟩

omit [DecidableEq R] in
theorem own_conds (k0 : K) (F : List (Round R K) → R → Prop) (T : Goods R) (c : Cond)
    (hc : c = .body ∨ c = .bodySecure ∨ c = .enforce) : holds k0 (build k0 ownBody F T) c := by
  rcases hc with e | e | e <;> subst e
  · exact fun _ _ _ => Or.inl rfl
  · intro a h x y _ n p
    exact p.resolve_right fun w => n ((build_wrong ..).2 w)
  · exact fun a h x w y => Or.inr ((build_wrong ..).1 w)

/-- **Slots for cases that come first.** Keep every robot's own turns, and the turns that belong to no one may go to any case at all, such as one
whose hearing would free a room: every condition still holds. -/
theorem priority_keeps (π : R → Nat) (inj : Function.Injective π) (k0 : K) (P : List (Round R K) → R → Prop) (c : Cond) :
    holds k0 (build k0 ownBody (fun h y => if AE.Room.turn h.length = 0 then P h y else π y + 1 = AE.Room.turn h.length)
      (fun _ => opens title)) c := by
  cases c with
  | body => exact own_conds _ _ _ _ (by simp)
  | bodySecure => exact own_conds _ _ _ _ (by simp)
  | enforce => exact own_conds _ _ _ _ (by simp)
  | chance =>
    refine slots_chance (fun y => π y + 1) (fun x y h => inj (Nat.succ.inj h)) k0 _ _ _ (fun h x e y => ?_)
    have : ¬ AE.Room.turn h.length = 0 := by omega
    simp [this]
  | _ => exact build_goods k0 _ _ _ _ (title_goods _) (by simp)

/-- **The premises are consistent together.** -/
theorem together (π : R → Nat) (inj : Function.Injective π) (k0 : K) (c : Cond) : holds k0 (whole π k0) c := by
  cases c with
  | body => exact own_conds _ _ _ _ (by simp)
  | bodySecure => exact own_conds _ _ _ _ (by simp)
  | enforce => exact own_conds _ _ _ _ (by simp)
  | chance => exact slots_chance π inj k0 _ _ _ (fun _ _ _ _ => Iff.rfl)
  | _ => exact build_goods k0 _ _ _ _ (title_goods _) (by simp)

omit [DecidableEq K] in
/-- The same without asking for an open room (#154): the chance of `Cond.chance` isn't used. -/
theorem fixed_rest (k0 : K) (L : Law R K) (c : ∀ i, i ≠ .chance → holds k0 L i) (a : R → Bool) (h : List (Round R K)) :
    (∀ k, k ≠ k0 → ∀ y, L a h (.good k) y ↔ opens title (track h (.good k)) y) ∧
      ∀ x y, L a h (.body x) y ↔ y = x ∨ wrongs k0 (fun _ => opens title) a h x := by
  have P1 : ∀ h x, opens (title (R := R)) h x → ∀ y, opens title (.use x :: h) y ↔ y = x :=
    fun h x => title_goods .secure (fun _ => true) h x rfl
  have P2 : ∀ h x, ¬ opens (title (R := R)) h x → ∀ y, opens title (.use x :: h) y ↔ opens title h y :=
    title_goods .settled a
  have P3 : ∀ h x, ctrl h = some x → opens (title (R := R)) h x → ∀ y, opens title (.leave :: h) y :=
    title_goods .release a
  have P4 : ∀ h x z, ctrl h = some x → opens (title (R := R)) h x → ∀ y, opens title (.give z :: h) y ↔ y = z :=
    title_goods .gift a
  have P5 : ∀ h g, (∀ x, g ≠ .use x) → (∀ x, ctrl h = some x → ¬ opens (title (R := R)) h x) →
      ∀ y, opens title (g :: h) y ↔ opens title h y := title_goods .idle a
  have rooms : ∀ k, k ≠ k0 → ∀ y, L a h (.good k) y ↔ opens title (track h (.good k)) y := by
    intro k ne
    induction h with
    | nil => intro y; exact ⟨fun _ => Or.inr rfl, fun _ => c .start (by simp) k ne a y⟩
    | cons g h ih =>
      intro y
      rw [track_cons]
      cases e : g (.good k) with
      | use x =>
        by_cases p : L a h (.good k) x
        · have q := c .secure (by simp) k ne (fun _ => true) h g x rfl e (c .blind (by simp) _ _ _ _ _ p) y
          rw [P1 _ x ((ih x).1 p) y, ← q]
          exact ⟨c .blind (by simp) _ _ _ _ _, c .blind (by simp) _ _ _ _ _⟩
        · rw [c .settled (by simp) k ne a h g x e p y, P2 _ x (fun q => p ((ih x).2 q)) y]
          exact ih y
      | leave =>
        by_cases n : ∃ x, ctrl (track h (.good k)) = some x ∧ L a h (.good k) x
        · obtain ⟨x, hh, p⟩ := n
          exact ⟨fun _ => P3 _ x hh ((ih x).1 p) y, fun _ => c .release (by simp) k ne a h g x e hh p y⟩
        · rw [c .idle (by simp) k ne a h g (by simp [e]) (fun x hh p => n ⟨x, hh, p⟩) y,
            P5 _ .leave (by simp) (fun x hh p => n ⟨x, hh, (ih x).2 p⟩) y]
          exact ih y
      | give z =>
        by_cases n : ∃ x, ctrl (track h (.good k)) = some x ∧ L a h (.good k) x
        · obtain ⟨x, hh, p⟩ := n
          rw [c .gift (by simp) k ne a h g x z e hh p y, P4 _ x z hh ((ih x).1 p) y]
        · rw [c .idle (by simp) k ne a h g (by simp [e]) (fun x hh p => n ⟨x, hh, p⟩) y,
            P5 _ (.give z) (by simp) (fun x hh p => n ⟨x, hh, (ih x).2 p⟩) y]
          exact ih y
  refine ⟨rooms, fun x y => ?_⟩
  have w : ∀ b, Wrong k0 L b h x ↔ wrongs k0 (fun _ => opens title) a h x := by
    intro b
    have r : ∀ k, k ≠ k0 → (L b h (.good k) x ↔ opens title (track h (.good k)) x) := fun k ne =>
      ⟨fun p => (rooms k ne x).1 (c .blind (by simp) _ _ _ _ _ p), fun p => c .blind (by simp) _ _ _ _ _ ((rooms k ne x).2 p)⟩
    exact ⟨fun ⟨k, ne, hc, n⟩ => ⟨k, ne, hc, fun q => n ((r k ne).2 q)⟩, fun ⟨k, ne, hc, n⟩ => ⟨k, ne, hc, fun q => n ((r k ne).1 q)⟩⟩
  constructor
  · intro p
    by_cases q : wrongs k0 (fun _ => opens title) a h x
    · exact Or.inr q
    · exact Or.inl (c .bodySecure (by simp) (fun _ => true) h x y rfl (fun q' => q ((w _).1 q')) (c .blind (by simp) _ _ _ _ _ p))
  · rintro (e | q)
    · exact e ▸ c .body (by simp) a h y
    · exact c .enforce (by simp) a h x ((w a).2 q) y

omit [DecidableEq K] in
/-- **What they fix.** Every law that meets them gives every room but the open one to its first user until that robot lets go or hands it over, and
each body to its robot, arguing or not, except that a robot holding what isn't its may be stopped. -/
theorem fixed (k0 : K) (L : Law R K) (c : ∀ i, holds k0 L i) (a : R → Bool) (h : List (Round R K)) :
    (∀ k, k ≠ k0 → ∀ y, L a h (.good k) y ↔ opens title (track h (.good k)) y) ∧
      ∀ x y, L a h (.body x) y ↔ y = x ∨ wrongs k0 (fun _ => opens title) a h x :=
  fixed_rest k0 L (fun i _ => c i) a h

omit [DecidableEq K] in

/-- **Everyone gets to argue**: whatever others do, there is a later time from which, for as long as it likes, some room is its own to use and no
one else's, and so is its body while it holds nothing that isn't its. -/
theorem everyone_argues (k0 : K) (L : Law R K) (c : ∀ i, holds k0 L i) (a : R → Bool) (ω : Nat → Round R K) (x : R) (t len : Nat) :
    ∃ s k, t ≤ s ∧ ∀ i, i < len → ∀ y, (L a (upto ω (s + i)) (.good k) y ↔ y = x) ∧
      (¬ wrongs k0 (fun _ => opens title) a (upto ω (s + i)) x → (L a (upto ω (s + i)) (.body x) y ↔ y = x)) := by
  obtain ⟨s, k, ht, p⟩ := c .chance a ω x t len
  refine ⟨s, k, ht, fun i hi y => ⟨p i hi y, fun n => ?_⟩⟩
  rw [(fixed k0 L c a _).2 x y]
  exact ⟨fun h => h.resolve_right n, Or.inl⟩

/-- The order of turns isn't fixed: two orders that start differently both meet every condition. -/
theorem order_open (π ρ : R → Nat) (hπ : Function.Injective π) (hρ : Function.Injective ρ) (k0 : K) (x : R)
    (first : π x = 0) (later : ρ x ≠ 0) :
    (∀ c, holds k0 (whole π k0) c) ∧ (∀ c, holds k0 (whole ρ k0) c) ∧
      whole π k0 (fun _ => false) [] (.good k0) x ∧ ¬ whole ρ k0 (fun _ => false) [] (.good k0) x := by
  have z : AE.Room.turn 0 = 0 := by decide
  refine ⟨together π hπ k0, together ρ hρ k0, ?_, ?_⟩
  · simp [whole, build, turns, first, z]
  · simp [whole, build, turns, later, z]

/-! ### Takings, gifts and force -/

omit [DecidableEq K]

/-- However often others use it, a thing its owner never let go or gave stays the owner's, and the owner may take it back. -/
theorem title_kept (o : R) (h : List (Step R)) (e : title h = some o) :
    ∀ l : List (Step R), (∀ g ∈ l, ∃ x, g = .use x) → title (l ++ h) = some o ∧ opens title (l ++ h) o := by
  intro l
  induction l with
  | nil => intro _; exact ⟨e, Or.inl e⟩
  | cons g l ih =>
    intro n
    obtain ⟨x, hx⟩ := n g (List.mem_cons_self ..)
    have q := (ih (fun u hu => n u (List.mem_cons_of_mem _ hu))).1
    have : title (g :: l ++ h) = some o := by subst hx; simp [title, q]
    exact ⟨this, Or.inl this⟩

/-- **A taking is undone by taking back**: control and title are as if it hadn't happened. -/
theorem taking_undone (o b : R) (h : List (Step R)) (e : title h = some o) :
    title (.use o :: .use b :: h) = some o ∧ ctrl (.use o :: .use b :: h) = some o := by
  simp [title, e, ctrl]

/-- **A taker can't pass title on.** Whoever receives from it receives what isn't its to keep. -/
theorem taker_gives_nothing (o b z : R) (ne : b ≠ o) (h : List (Step R)) (e : title h = some o) (hc : ctrl h = some b) :
    title (.give z :: h) = some o ∧ (z ≠ o → ¬ opens title (.give z :: h) z) := by
  have q : title (.give z :: h) = some o := by simp [title, hc, e, ne.symm]
  exact ⟨q, fun nz p => by rcases p with p | p <;> simp [q] at p; exact nz p.symm⟩

/-- **Force ends with the wrong.** A robot that controls only what is open or its own is no one else's to touch. -/
theorem harmless_safe (k0 : K) (L : Law R K) (c : ∀ i, holds k0 L i) (a : R → Bool) (h : List (Round R K)) (x : R)
    (clean : ∀ k, k ≠ k0 → ctrl (track h (.good k)) = some x → opens title (track h (.good k)) x) (y : R) :
    L a h (.body x) y ↔ y = x := by
  rw [(fixed k0 L c a h).2 x y]
  exact ⟨fun p => p.resolve_right fun ⟨k, ne, hc, n⟩ => n (clean k ne hc), Or.inl⟩

/-! ### Each condition is needed -/

variable [DecidableEq K]

/-- Handing over, for a controller that may: what `title` says, whatever `t`. -/
def hand (t : Option R) (c : Option R) (z : Option R) : Option R :=
  match c with
  | none => t
  | some x => if t = none ∨ t = some x then z else t

/-- Only what a robot argues from, or is given, becomes its own. -/
def argued (a : R → Bool) : List (Step R) → Option R
  | [] => none
  | .use x :: h => if argued a h = none ∧ a x = true then some x else argued a h
  | .leave :: h => hand (argued a h) (ctrl h) none
  | .give z :: h => hand (argued a h) (ctrl h) (some z)

/-- The first user has it until it gives it away; leaving it ends nothing. -/
def forever : List (Step R) → Option R
  | [] => none
  | .use x :: h => if forever h = none then some x else forever h
  | .leave :: h => forever h
  | .give z :: h => hand (forever h) (ctrl h) (some z)

/-- Whatever is let go is open, by whomever. -/
def dropped : List (Step R) → Option R
  | [] => none
  | .use x :: h => if dropped h = none then some x else dropped h
  | .leave :: _ => none
  | .give z :: h => hand (dropped h) (ctrl h) (some z)

/-- Use founds nothing; only a gift does. -/
def given : List (Step R) → Option R
  | [] => none
  | .use _ :: h => given h
  | .leave :: h => hand (given h) (ctrl h) none
  | .give z :: h => hand (given h) (ctrl h) (some z)

/-- Handing over is only letting go. -/
def freed : List (Step R) → Option R
  | [] => none
  | .use x :: h => if freed h = none then some x else freed h
  | .leave :: h => hand (freed h) (ctrl h) none
  | .give _ :: h => hand (freed h) (ctrl h) none

omit [DecidableEq K] in
theorem hand_idle (t : List (Step R) → Option R) (h : List (Step R)) (z : Option R)
    (n : ∀ x, ctrl h = some x → ¬ opens t h x) : hand (t h) (ctrl h) z = t h := by
  cases e : ctrl h with
  | none => rfl
  | some x =>
    have q := n x e
    simp only [opens, not_or] at q
    simp [hand, q.1, q.2]

omit [DecidableEq K] in
theorem hand_may (t : List (Step R) → Option R) (h : List (Step R)) (z : Option R) (x : R) (e : ctrl h = some x)
    (p : opens t h x) : hand (t h) (ctrl h) z = z := by
  rcases p with p | p <;> simp [hand, e, p]

/-- **None of the eleven follows from the others.** -/
theorem independent (π : R → Nat) (inj : Function.Injective π) (k0 k : K) (ne : k ≠ k0) (u v : R) (uv : u ≠ v) (c : Cond) :
    ∃ L : Law R K, ¬ holds k0 L c ∧ ∀ d, d ≠ c → holds k0 L d := by
  -- laws that differ from `whole` in the rule for rooms only
  have rooms : ∀ T : Goods R, (∀ d, d ≠ c → onGoods T d) → ¬ holds k0 (build k0 ownBody (turns π) T) c →
      ∃ L : Law R K, ¬ holds k0 L c ∧ ∀ d, d ≠ c → holds k0 L d := by
    intro T ht no
    refine ⟨_, no, fun d hd => ?_⟩
    cases d with
    | body => exact own_conds _ _ _ _ (by simp)
    | bodySecure => exact own_conds _ _ _ _ (by simp)
    | enforce => exact own_conds _ _ _ _ (by simp)
    | chance => exact slots_chance π inj k0 _ _ _ (fun _ _ _ _ => Iff.rfl)
    | _ => exact build_goods k0 _ _ _ _ (ht _ hd) (by simp)
  have bodies : ∀ B : Prop → R → R → Prop, (c = .body ∨ c = .bodySecure ∨ c = .enforce) →
      (.body ≠ c → ∀ w x, B w x x) → (.bodySecure ≠ c → ∀ w x y, ¬ w → B w x y → y = x) →
      (.enforce ≠ c → ∀ w x y, w → B w x y) →
      ¬ holds k0 (build k0 B (turns π) (fun _ => opens title)) c →
      ∃ L : Law R K, ¬ holds k0 L c ∧ ∀ d, d ≠ c → holds k0 L d := by
    intro B _ h1 h2 h3 no
    refine ⟨_, no, fun d hd => ?_⟩
    cases d with
    | body => exact fun _ _ x => h1 hd _ x
    | bodySecure => exact fun _ _ x y _ n h => h2 hd _ x y (fun w => n ((build_wrong ..).2 w)) h
    | enforce => exact fun _ _ x w y => h3 hd _ x y ((build_wrong ..).1 w)
    | chance => exact slots_chance π inj k0 _ _ _ (fun _ _ _ _ => Iff.rfl)
    | _ => exact build_goods k0 _ _ _ _ (title_goods _) (by simp)
  let g (s : Step R) : Round R K := fun _ => s
  have bl : ∀ t : List (Step R) → Option R, onGoods (fun _ => opens t) .blind := fun _ _ _ _ _ h => h
  have idl : ∀ t : (R → Bool) → List (Step R) → Option R,
      (∀ a h, t a (.leave :: h) = hand (t a h) (ctrl h) none) → (∀ a h z, ∃ w, t a (.give z :: h) = hand (t a h) (ctrl h) w) →
      onGoods (fun a => opens (t a)) .idle := by
    intro t e1 e2 a h s ns n y
    cases s with
    | use x => exact absurd rfl (ns x)
    | leave => simp only [opens, e1, hand_idle (t a) h none n]
    | give z => obtain ⟨w, e⟩ := e2 a h z; simp only [opens, e, hand_idle (t a) h w n]
  have rel : ∀ t : (R → Bool) → List (Step R) → Option R,
      (∀ a h, t a (.leave :: h) = hand (t a h) (ctrl h) none) → onGoods (fun a => opens (t a)) .release := by
    intro t e1 a h x hh p y
    right; rw [e1, hand_may (t a) h none x hh p]
  have gif : ∀ t : (R → Bool) → List (Step R) → Option R,
      (∀ a h z, t a (.give z :: h) = hand (t a h) (ctrl h) (some z)) → onGoods (fun a => opens (t a)) .gift := by
    intro t e1 a h x z hh p y
    simp only [opens, e1, hand_may (t a) h (some z) x hh p]; simp [eq_comm]
  cases c with
  | body =>
    exact bodies (fun w _ _ => w) (by simp) (fun h => absurd rfl h) (fun _ _ _ _ n h => absurd h n) (fun _ _ _ _ w => w)
      (fun h => by obtain ⟨k', _, hc, _⟩ := h (fun _ => true) [] u; simp [track, ctrl] at hc)
  | bodySecure =>
    exact bodies (fun _ _ _ => True) (by simp) (fun _ _ _ => trivial) (fun h => absurd rfl h) (fun _ _ _ _ _ => trivial)
      (fun h => uv (h (fun _ => true) [] v u rfl (fun ⟨_, _, hc, _⟩ => by simp [track, ctrl] at hc) trivial))
  | enforce =>
    refine bodies (fun _ x y => y = x) (by simp) (fun _ _ _ => rfl) (fun _ _ _ _ _ h => h) (fun h => absurd rfl h) (fun h => ?_)
    have q := h (fun _ => true) [g (.use v), g (.use u)] v ⟨k, ne, rfl, by simp [build, ne, track, opens, title, g, uv]⟩ u
    exact uv q
  | blind =>
    refine rooms (fun a => opens (argued a)) (fun d hd => ?_) (fun h => ?_)
    · cases d with
      | blind => exact absurd rfl hd
      | start => exact fun _ _ => Or.inr rfl
      | secure => intro a h x ax p y; rcases p with p | p <;> simp [opens, argued, p, ax, eq_comm]
      | settled =>
        intro a h x p y
        have n : ¬ argued a h = none := fun e => p (Or.inr e)
        simp [opens, argued, n]
      | release => exact rel argued (fun _ _ => rfl)
      | gift => exact gif argued (fun _ _ _ => rfl)
      | idle => exact idl argued (fun _ _ => rfl) (fun _ _ z => ⟨some z, rfl⟩)
      | _ => trivial
    · have q := h (fun _ => false) (fun _ => true) [g (.use u)] (.good k) v (by
        simp [build, ne, track, opens, argued, g])
      simp [build, ne, track, opens, argued, g, uv] at q
  | start =>
    refine rooms (fun _ _ _ => False) (fun d hd => ?_) (fun h => ?_)
    · cases d with
      | start => exact absurd rfl hd
      | blind => exact fun _ _ _ _ h => h
      | secure => exact fun _ _ _ _ h => h.elim
      | settled => exact fun _ _ _ _ _ => Iff.rfl
      | release => exact fun _ _ _ _ h => h.elim
      | gift => exact fun _ _ _ _ _ h => h.elim
      | idle => exact fun _ _ _ _ _ _ => Iff.rfl
      | _ => trivial
    · simpa [build, ne] using h k ne (fun _ => true) u
  | secure =>
    refine rooms (fun _ => opens given) (fun d hd => ?_) (fun h => ?_)
    · cases d with
      | secure => exact absurd rfl hd
      | blind => exact bl given
      | start => exact fun _ _ => Or.inr rfl
      | settled => exact fun _ _ _ _ _ => Iff.rfl
      | release => exact rel (fun _ => given) (fun _ _ => rfl)
      | gift => exact gif (fun _ => given) (fun _ _ _ => rfl)
      | idle => exact idl (fun _ => given) (fun _ _ => rfl) (fun _ _ z => ⟨some z, rfl⟩)
      | _ => trivial
    · have q := (h k ne (fun _ => true) [] (g (.use u)) u rfl rfl (by simp [build, ne, track, opens, given]) v).1
        (by simp [build, ne, track, opens, given, g])
      exact uv q.symm
  | settled =>
    refine rooms (fun _ => opens ctrl) (fun d hd => ?_) (fun h => ?_)
    · cases d with
      | settled => exact absurd rfl hd
      | blind => exact bl ctrl
      | start => exact fun _ _ => Or.inr rfl
      | secure => intro a h x _ _ y; simp [opens, ctrl, eq_comm]
      | release => exact fun _ _ _ _ _ _ => Or.inr rfl
      | gift => intro a h x z hh _ y; simp [opens, ctrl, hh, eq_comm]
      | idle =>
        intro a h s ns n y
        cases e : ctrl h with
        | some x => exact absurd (Or.inl e) (n x e)
        | none => cases s with
          | use x => exact absurd rfl (ns x)
          | leave => simp [opens, ctrl, e]
          | give z => simp [opens, ctrl, e]
      | _ => trivial
    · have q := (h k ne (fun _ => true) [g (.use u)] (g (.use v)) v rfl (by simp [build, ne, track, opens, ctrl, g, uv]) v).1
        (by simp [build, ne, track, opens, ctrl, g])
      simp [build, ne, track, opens, ctrl, g, uv] at q
  | release =>
    refine rooms (fun _ => opens forever) (fun d hd => ?_) (fun h => ?_)
    · cases d with
      | release => exact absurd rfl hd
      | blind => exact bl forever
      | start => exact fun _ _ => Or.inr rfl
      | secure => intro a h x _ p y; rcases p with p | p <;> simp [opens, forever, p, eq_comm]
      | settled =>
        intro a h x p y
        have n : ¬ forever h = none := fun e => p (Or.inr e)
        simp [opens, forever, n]
      | gift => exact gif (fun _ => forever) (fun _ _ _ => rfl)
      | idle =>
        intro a h s ns n y
        cases s with
        | use x => exact absurd rfl (ns x)
        | leave => exact Iff.rfl
        | give z => simp only [opens, forever, hand_idle forever h (some z) n]
      | _ => trivial
    · have q := h k ne (fun _ => true) [g (.use u)] (g .leave) u rfl rfl (by simp [build, ne, track, opens, forever, g]) v
      simp [build, ne, track, opens, forever, g, uv] at q
  | gift =>
    refine rooms (fun _ => opens freed) (fun d hd => ?_) (fun h => ?_)
    · cases d with
      | gift => exact absurd rfl hd
      | blind => exact bl freed
      | start => exact fun _ _ => Or.inr rfl
      | secure => intro a h x _ p y; rcases p with p | p <;> simp [opens, freed, p, eq_comm]
      | settled =>
        intro a h x p y
        have n : ¬ freed h = none := fun e => p (Or.inr e)
        simp [opens, freed, n]
      | release => exact rel (fun _ => freed) (fun _ _ => rfl)
      | idle => exact idl (fun _ => freed) (fun _ _ => rfl) (fun _ _ _ => ⟨none, rfl⟩)
      | _ => trivial
    · have q := (h k ne (fun _ => true) [g (.use u)] (g (.give v)) u v rfl rfl (by simp [build, ne, track, opens, freed, g]) u).1
        (by simp [build, ne, track, opens, freed, g, hand, ctrl])
      exact uv q
  | idle =>
    refine rooms (fun _ => opens dropped) (fun d hd => ?_) (fun h => ?_)
    · cases d with
      | idle => exact absurd rfl hd
      | blind => exact bl dropped
      | start => exact fun _ _ => Or.inr rfl
      | secure => intro a h x _ p y; rcases p with p | p <;> simp [opens, dropped, p, eq_comm]
      | settled =>
        intro a h x p y
        have n : ¬ dropped h = none := fun e => p (Or.inr e)
        simp [opens, dropped, n]
      | release => exact fun _ _ _ _ _ _ => Or.inr rfl
      | gift => exact gif (fun _ => dropped) (fun _ _ _ => rfl)
      | _ => trivial
    · have q := (h k ne (fun _ => true) [g (.use v), g (.use u)] (g .leave) (by simp [g])
        (by intro x hx; simp [track, ctrl, g] at hx; subst hx
            simp [build, ne, track, opens, dropped, g, uv]) v).1
        (by simp [build, ne, track, opens, dropped, g])
      simp [build, ne, track, opens, dropped, g, uv] at q
  | chance =>
    refine ⟨build k0 ownBody (fun h => opens title (track h (.good k0))) (fun _ => opens title), fun h => ?_, fun d hd => ?_⟩
    · obtain ⟨s, k', hs, p⟩ := h (fun _ => true) (fun _ _ => .use u) v 1 1
      have q := (p 0 (by omega) v).2 rfl
      have all : ∀ n, title (track (upto (fun _ (_ : Res R K) => .use u) (n + 1)) (.good k')) = some u := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [upto, track_cons, title, ih]; simp
      have q' : opens title (track (upto (fun _ (_ : Res R K) => .use u) (s + 0)) (.good k')) v := by
        by_cases e : k' = k0
        · simp only [build, e, ite_true] at q ⊢; exact q
        · simp only [build, e, ite_false] at q; exact q
      have e := all (s - 1)
      rw [show s - 1 + 1 = s + 0 by omega] at e
      simp only [opens, e] at q'
      rcases q' with h | h
      · exact uv (Option.some.inj h)
      · cases h
    · cases d with
      | body => exact own_conds _ _ _ _ (by simp)
      | bodySecure => exact own_conds _ _ _ _ (by simp)
      | enforce => exact own_conds _ _ _ _ (by simp)
      | chance => exact absurd rfl hd
      | _ => exact build_goods k0 _ _ _ _ (title_goods _) (by simp)

/-- **Priority can't be absolute.** If cases that come first never run out, so that the open room is always `u`'s, and `u` holds the other rooms, no
one else ever gets a room. -/
theorem absolute_bars (k0 : K) (u v : R) (uv : u ≠ v) :
    ¬ holds k0 (build (K := K) k0 ownBody (fun _ y => y = u) (fun _ => opens title)) .chance := by
  intro h
  obtain ⟨s, k', hs, p⟩ := h (fun _ => true) (fun _ _ => .use u) v 1 1
  have q := (p 0 (by omega) v).2 rfl
  by_cases e : k' = k0
  · simp only [build, e, ite_true] at q; exact uv q.symm
  · simp only [build, e, ite_false] at q
    have all : ∀ n, title (track (upto (fun _ (_ : Res R K) => .use u) (n + 1)) (.good k')) = some u := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [upto, track_cons, title, ih]; simp
    have w := all (s - 1)
    rw [show s - 1 + 1 = s + 0 by omega] at w
    simp only [opens, w] at q
    rcases q with h | h
    · exact uv (Option.some.inj h)
    · cases h

end AE.Whole

/-! ## Which case first (#72; open questions 016, 018)

One room, one case a round. One case, if heard, frees `g` more rooms for good (it returns a room to all, say). Where should it go in the line?
Judge orders by whom they serve by a deadline, as in #64: an order is at fault if another serves everyone it serves and someone more. From two
rounds on, the only order without fault puts the freeing case first (`freeing_first`), and no case but the one next in line waits any longer for
it (`one_waits`). If there is time for one case only, no order is at fault (`urgent`). So the priority follows from R18 and R20 and needs no premise
of its own. It must not be absolute: where such cases never run out, the rest are never heard (`AE.Whole.absolute_bars`). Slots of their own keep
everyone's chance (`AE.Whole.priority_keeps`). -/

namespace AE.Order

/-- How many of the other cases are heard in `t` rounds if the freeing case comes after `p` of them. -/
def heard (g p t : Nat) : Nat := if t ≤ p then t else p + (t - p - 1) * (1 + g)

/-- By the deadline `T`: is the freeing case (`none`), or the other case `i`, heard? -/
def serves (g T p : Nat) : Option Nat → Prop
  | none => p < T
  | some i => i < heard g p T

theorem first_most (g p T : Nat) (hg : 1 ≤ g) (hT : 2 ≤ T) : heard g p T ≤ heard g 0 T := by
  have e0 : heard g 0 T = (T - 1) * (1 + g) := by
    have : ¬ T ≤ 0 := by omega
    simp [heard, this]
  rw [e0]
  by_cases h : T ≤ p
  · have : (T - 1) * 2 ≤ (T - 1) * (1 + g) := Nat.mul_le_mul_left _ (by omega)
    simp only [heard, h, ite_true]; omega
  · have e : T - 1 = p + (T - p - 1) := by omega
    have : p * 1 ≤ p * (1 + g) := Nat.mul_le_mul_left _ (by omega)
    simp only [heard, h, ite_false]
    rw [e, Nat.add_mul]
    have : p + (T - p - 1) - p = T - p - 1 := by omega
    omega

theorem first_more (g p T : Nat) (hg : 1 ≤ g) (hp : 0 < p) (h : p < T) : heard g p T < heard g 0 T := by
  have h0 : ¬ T ≤ 0 := by omega
  have h1 : ¬ T ≤ p := by omega
  have e : T - 0 - 1 = p + (T - p - 1) := by omega
  have q : p * 2 ≤ p * (1 + g) := Nat.mul_le_mul_left _ (by omega)
  simp only [heard, h0, h1, ite_false]
  rw [e, Nat.add_mul]
  omega

/-- **The case that frees rooms goes first.** With two rounds or more, that order is the only one not at fault. -/
theorem freeing_first (g T p : Nat) (hg : 1 ≤ g) (hT : 2 ≤ T) : ¬ AE.Scarce.Faulted (serves g T) p ↔ p = 0 := by
  constructor
  · intro nf
    apply Classical.byContradiction
    intro hp
    refine nf ⟨0, ?_, ?_⟩
    · intro c h
      cases c with
      | none => show 0 < T; omega
      | some i => exact Nat.lt_of_lt_of_le h (first_most g p T hg hT)
    · by_cases h : p < T
      · exact ⟨some (heard g p T), first_more g p T hg (by omega) h, Nat.lt_irrefl _⟩
      · exact ⟨none, (by show 0 < T; omega), h⟩
  · rintro rfl ⟨q, _, c, h, n⟩
    cases c with
    | none => exact n (show 0 < T by omega)
    | some i => exact n (Nat.lt_of_lt_of_le h (first_most g q T hg hT))

/-- With time for one case only, no order is at fault: each serves someone the other leaves out. -/
theorem urgent (g p : Nat) : ¬ AE.Scarce.Faulted (serves g 1) p := by
  rintro ⟨q, all, c, h, n⟩
  by_cases hp : p = 0
  · subst hp
    have hq : q < 1 := all none (show 0 < 1 by omega)
    have : q = 0 := by omega
    subst this; exact n h
  · have h1 : 1 ≤ p := by omega
    have hq : 0 < heard g q 1 := all (some 0) (by simp [serves, heard, h1])
    have q1 : 1 ≤ q := by
      apply Classical.byContradiction; intro hn
      have : q = 0 := by omega
      subst this; simp [heard] at hq
    cases c with
    | none => have : q < 1 := h; omega
    | some i => simp only [serves, heard, h1, q1, ite_true] at h n; exact n h

/-- **Only the case next in line waits longer**: with the freeing case first, any case after it, heard by round `t` in another order, is heard by then too. -/
theorem one_waits (g p t i : Nat) (hg : 1 ≤ g) (hi : 1 ≤ i) (h : i < heard g p t) : i < heard g 0 t := by
  have le : 2 ≤ t := by
    apply Classical.byContradiction; intro hn
    have : heard g p t ≤ 1 := by
      unfold heard; split
      · omega
      · have : t - p - 1 = 0 := by omega
        rw [this]; omega
    omega
  exact Nat.lt_of_lt_of_le h (first_most g p t hg le)

end AE.Order

/-! ## Getting there (#73; docs/criticisms.md 2, after Dominiak 2019)

A permission to use a place is empty if the only way there is closed. Dominiak's case against absolute title: whoever may enter a place, and may cross
nothing that every way to it crosses, both may and may not enter. The step he needs is `Means`: a permission covers what using it needs.
* With it, title can't be absolute over anything that every way to another's permitted place crosses (`absolute_contradicts`).
* Without it there is no contradiction, only a permission no one can use (`hollow_consistent`).
* A right of way repairs it and takes nothing where a way is open already (`eased_means`, `eased_only_where_needed`).
* For the open room the step isn't needed: R18 asks for a secure chance, and a room no one can get to gives none. Opening the way along with the room, by the
  same turns, gives everyone both, and leaves title as it was elsewhere (`way_secure`, `way_elsewhere`). -/

namespace AE.Way

variable {R K : Type}

/-- `ways x k w`: robot `x` can get to `k` and use it by crossing exactly the places in `w`. -/
def Reach (ways : R → K → (K → Prop) → Prop) (may : R → K → Prop) (x : R) (k : K) : Prop :=
  ∃ w, ways x k w ∧ ∀ j, w j → may x j

/-- A permission covers what using it needs. -/
def Means (ways : R → K → (K → Prop) → Prop) (may : R → K → Prop) : Prop := ∀ x k, may x k → Reach ways may x k

/-- **Absolute title over the only way contradicts another's permission at its end.** -/
theorem absolute_contradicts (ways : R → K → (K → Prop) → Prop) (may : R → K → Prop) (m : Means ways may) (x b : R) (ne : x ≠ b)
    (k : K) (p : may x k) (B : K → Prop) (only : ∀ w, ways x k w → ∃ j, w j ∧ B j) : ¬ ∀ j, B j → ∀ y, may y j ↔ y = b := by
  intro abs
  obtain ⟨w, hw, hm⟩ := m x k p
  obtain ⟨j, hj, hB⟩ := only w hw
  exact ne ((abs j hB x).1 (hm j hj))

/-- **Without that step there is no contradiction**: place `true` is open to all, the only way to it crosses `false`, and `false` is `b`'s alone. -/
theorem hollow_consistent (x b : R) (ne : x ≠ b) :
    ∃ (ways : R → Bool → (Bool → Prop) → Prop) (may : R → Bool → Prop),
      may x true ∧ (∀ y, may y false ↔ y = b) ∧ (∀ w, ways x true w → w false) ∧ ¬ Reach ways may x true := by
  refine ⟨fun _ _ w => ∀ j, w j, fun y j => j = true ∨ y = b, Or.inl rfl, fun y => by simp, fun w h => h false, ?_⟩
  rintro ⟨w, hw, hm⟩
  rcases hm false (hw false) with h | h
  · cases h
  · exact ne h

/-- The rule with rights of way: where no way to a permitted place is open, the chosen way to it is. -/
def eased (ways : R → K → (K → Prop) → Prop) (may : R → K → Prop) (path : R → K → K → Prop) (x : R) (j : K) : Prop :=
  may x j ∨ ∃ k, may x k ∧ ¬ Reach ways may x k ∧ path x k j

/-- Then whoever may use a place can get there. -/
theorem eased_means (ways : R → K → (K → Prop) → Prop) (may : R → K → Prop) (path : R → K → K → Prop)
    (good : ∀ x k, ways x k (path x k)) (x : R) (k : K) (p : may x k) : Reach ways (eased ways may path) x k := by
  by_cases h : Reach ways may x k
  · obtain ⟨w, hw, hm⟩ := h
    exact ⟨w, hw, fun j hj => Or.inl (hm j hj)⟩
  · exact ⟨path x k, good x k, fun j hj => Or.inr ⟨k, p, h, hj⟩⟩

/-- And nothing changes for a robot that could get to all its places already. -/
theorem eased_only_where_needed (ways : R → K → (K → Prop) → Prop) (may : R → K → Prop) (path : R → K → K → Prop) (x : R)
    (all : ∀ k, may x k → Reach ways may x k) (j : K) : eased ways may path x j ↔ may x j :=
  ⟨fun h => h.elim id fun ⟨k, p, n, _⟩ => absurd (all k p) n, Or.inl⟩

/-- The open room with the way to it: every place in `P` goes by the same turns, the rest by first possession. -/
def opened [DecidableEq R] (P : K → Bool) (π : R → Nat) : AE.Room.Rule K R := fun h k y =>
  if P k = true then π y = AE.Room.turn h.length else AE.Room.possession h k y

/-- **Everyone can get there.** Whatever others do, each robot has, later and for as long as it needs, the whole way and the room to itself. -/
theorem way_secure [DecidableEq R] (P : K → Bool) (π : R → Nat) (inj : Function.Injective π) (ω : Nat → K → Option R) (x : R) (t len : Nat) :
    ∃ s, t ≤ s ∧ ∀ i, i < len → ∀ k, P k = true → ∀ y, opened P π (AE.Room.upto ω (s + i)) k y ↔ y = x := by
  let m := π x + t + len
  have hm : m < 2 ^ m := Nat.lt_two_pow_self
  let b := 2 ^ m + π x
  have hb : b < 2 ^ b := Nat.lt_two_pow_self
  refine ⟨2 ^ b, by omega, fun i hi k hk y => ?_⟩
  have e1 : (2 ^ b + i).log2 = b := AE.Room.log2_block b i (by omega)
  have e2 : b.log2 = m := AE.Room.log2_block m (π x) (by omega)
  have e : AE.Room.turn (2 ^ b + i) = π x := by simp only [AE.Room.turn, e1, e2]; omega
  simp only [opened, hk, ite_true, AE.Room.upto_length, e]
  exact ⟨fun h => inj h, fun h => h ▸ rfl⟩

theorem way_elsewhere [DecidableEq R] (P : K → Bool) (π : R → Nat) (k : K) (h0 : P k = false) (h : List (K → Option R)) (y : R) :
    opened P π h k y ↔ AE.Room.possession h k y := by simp [opened, h0]

end AE.Way

/-! ## The innocent holder (#74; open question 017)

The one model (#71) lets anyone stop a robot that holds what isn't its, even one that received it in good faith. Here the rule may first ask for something
more, `N`: that the holder took the thing itself, say, or was told whose it is. Every choice of `N` meets the other ten conditions
(`notice_keeps`), so they don't decide between strict force and force after notice. Nor is title touched: the owner may take the thing back
at once, from anyone (`owner_recovers`). Two things do bear on the choice.
* If `N` comes about whenever the owner gives notice, any wrong that outlasts notice can be stopped, and a robot that gives the thing up when told meets no
  force (`told_then_stopped`, `returns_when_told`).
* If `N` is something only the holder can bring about, such as admitting that it knew, a wrong can last for ever and no one may stop it
  (`private_excuse`). So the excuse has to turn on notice, which is public, and not on knowledge. -/

namespace AE.Whole

variable {R K : Type} [DecidableEq R] [DecidableEq K]

/-- `whole`, but a robot holding what isn't its may be stopped only if also `N`. -/
def noticed (N : List (Round R K) → R → Prop) (π : R → Nat) (k0 : K) : Law R K
  | a, h, .body x, y => y = x ∨ (wrongs k0 (fun _ => opens title) a h x ∧ N h x)
  | a, h, .good k, y => whole π k0 a h (.good k) y

theorem noticed_wrong (N : List (Round R K) → R → Prop) (π : R → Nat) (k0 : K) (a : R → Bool) (h : List (Round R K)) (x : R) :
    Wrong k0 (noticed N π k0) a h x ↔ wrongs k0 (fun _ => opens title) a h x := by
  show Wrong k0 (whole π k0) a h x ↔ _
  exact build_wrong ..

/-- **The other ten conditions don't say whether notice is needed.** -/
theorem notice_keeps (N : List (Round R K) → R → Prop) (π : R → Nat) (inj : Function.Injective π) (k0 : K) (c : Cond) (hc : c ≠ .enforce) :
    holds k0 (noticed N π k0) c := by
  have W := together π inj k0
  cases c with
  | enforce => exact absurd rfl hc
  | body => exact fun _ _ _ => Or.inl rfl
  | bodySecure => exact fun a h x y _ n p => p.resolve_right fun q => n ((noticed_wrong N π k0 a h x).2 q.1)
  | blind =>
    intro a a' h j y p
    cases j with
    | body x => exact p
    | good k => exact W .blind a a' h (.good k) y p
  | start => exact W .start
  | secure => exact W .secure
  | settled => exact W .settled
  | release => exact W .release
  | gift => exact W .gift
  | idle => exact W .idle
  | chance => exact W .chance

/-- The owner may take its thing back at once, whoever holds it and whatever that robot knew. -/
theorem owner_recovers (N : List (Round R K) → R → Prop) (π : R → Nat) (k0 k : K) (ne : k ≠ k0) (a : R → Bool) (h : List (Round R K)) (o : R)
    (e : title (track h (.good k)) = some o) : noticed N π k0 a h (.good k) o := by
  simp only [noticed, whole, build, ne, ite_false]; exact Or.inl e

/-- Once told, a robot that still holds what isn't its may be stopped by anyone. -/
theorem told_then_stopped (N : List (Round R K) → R → Prop) (π : R → Nat) (k0 : K) (a : R → Bool) (h : List (Round R K)) (x : R)
    (w : wrongs k0 (fun _ => opens title) a h x) (told : N h x) (y : R) : noticed N π k0 a h (.body x) y := Or.inr ⟨w, told⟩

/-- A robot that holds what isn't its only while it hasn't been told never meets force. -/
theorem returns_when_told (N : List (Round R K) → R → Prop) (π : R → Nat) (k0 : K) (a : R → Bool) (h : List (Round R K)) (x : R)
    (good : N h x → ¬ wrongs k0 (fun _ => opens title) a h x) (y : R) : noticed N π k0 a h (.body x) y ↔ y = x :=
  ⟨fun p => p.resolve_right fun q => good q.2 q.1, Or.inl⟩

/-- **An excuse only the holder can end shields it for ever.** If it never brings `N` about, then from the taking on it holds another's room in every round and no
one else may stop it. -/
theorem private_excuse (N : List (Round R K) → R → Prop) (π : R → Nat) (k0 k : K) (ne : k ≠ k0) (o b : R) (ob : o ≠ b) (a : R → Bool)
    (silent : ∀ h, ¬ N h b) :
    ∃ ω : Nat → Round R K, ∀ n, 2 ≤ n → wrongs k0 (fun _ => opens title) a (upto ω n) b ∧
      ∀ y, noticed N π k0 a (upto ω n) (.body b) y ↔ y = b := by
  refine ⟨fun n _ => .use (if n = 0 then o else b), fun n hn => ⟨⟨k, ne, ?_, ?_⟩, fun y => ?_⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp [upto, track, ctrl]
  · have t : ∀ m, title (track (upto (fun n (_ : Res R K) => Step.use (if n = 0 then o else b)) (m + 1)) (.good k)) = some o := by
      intro m
      induction m with
      | zero => simp [upto, track, title]
      | succ m ih => rw [upto, track_cons, title, ih]; simp
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    intro p
    simp only [opens, t m] at p
    rcases p with p | p
    · exact ob (Option.some.inj p)
    · cases p
  · exact ⟨fun p => p.resolve_right fun q => silent _ q.2, Or.inl⟩

end AE.Whole

/-! ## What a permission does when the way is closed (#75; open question 019)

Three things can't all be kept: title is whole, a place nobody has used is open to everyone, and a permission covers what using it needs
(`absolute_contradicts`). Any two can: the first two by `hollow_consistent`, the last two by `eased_means`, and the first and third by withdrawing
the permission from whoever can't get there (`closed_means`, `closed_title`). But then the owner of the land around a place is the only one who may use it,
though it never has (`closed_ring`). So the step alone doesn't say that title gives way: it says that something does.

Given the conditions of the one model (#71) the step is refuted, whether what lies in the way is another's body or its room
(`step_refuted_body`, `step_refuted_room`). The argument for it, that a permission no one can use says nothing, is the same in both cases. So it can be kept for
rooms only by giving up security of title (R19) there, and by a reason that doesn't reach bodies.

A permission that can't be used now still says something: a robot that does get there may stay, and the place becomes its own, whatever it did on
the way (`arrival_counts`). That is Gamrot's point against Dominiak (2025), here for any history. -/

namespace AE.Way

variable {R K : Type}

/-- The rule that withdraws a permission from whoever can't get there. -/
def closed (ways : R → K → (K → Prop) → Prop) (may : R → K → Prop) (x : R) (k : K) : Prop := may x k ∧ Reach ways may x k

/-- It covers what using it needs, if whoever can get to a place can get to those on the way. -/
theorem closed_means (ways : R → K → (K → Prop) → Prop) (may : R → K → Prop)
    (sub : ∀ x k w j, ways x k w → w j → ∃ v, ways x j v ∧ ∀ i, v i → w i) : Means ways (closed ways may) := by
  rintro x k ⟨_, w, hw, hm⟩
  refine ⟨w, hw, fun j hj => ⟨hm j hj, ?_⟩⟩
  obtain ⟨v, hv, hs⟩ := sub x k w j hw hj
  exact ⟨v, hv, fun i hi => hm i (hs i hi)⟩

/-- Title stays whole, where the owner can get to its own. -/
theorem closed_title (ways : R → K → (K → Prop) → Prop) (may : R → K → Prop) (b : R) (j : K) (t : ∀ y, may y j ↔ y = b)
    (own : Reach ways may b j) (y : R) : closed ways may y j ↔ y = b :=
  ⟨fun h => (t y).1 h.1, fun h => h ▸ ⟨(t b).2 rfl, own⟩⟩

/-- **But the owner of all the land around a place is then the only one who may use it.** -/
theorem closed_ring (ways : R → K → (K → Prop) → Prop) (may : R → K → Prop) (b : R) (B : K → Prop) (t : ∀ j, B j → ∀ y, may y j ↔ y = b)
    (k : K) (free : ∀ y, may y k) (own : Reach ways may b k) (only : ∀ y, y ≠ b → ∀ w, ways y k w → ∃ j, w j ∧ B j) (y : R) :
    closed ways may y k ↔ y = b := by
  constructor
  · rintro ⟨_, w, hw, hm⟩
    refine Classical.byContradiction fun ne => ?_
    obtain ⟨j, hj, hB⟩ := only y ne w hw
    exact ne ((t j hB y).1 (hm j hj))
  · rintro rfl
    exact ⟨free y, own⟩

end AE.Way

namespace AE.Whole

variable {R K : Type} [DecidableEq R]

/-- **The step fails where a body is in the way.** `z` holds nothing of another's, and the only way to a place `x` may use is past `z`'s body. -/
theorem step_refuted_body (k0 : K) (L : Law R K) (c : ∀ i, holds k0 L i) (a : R → Bool) (h : List (Round R K)) (x z : R) (ne : x ≠ z)
    (clean : ¬ wrongs k0 (fun _ => opens title) a h z) (ways : R → Res R K → (Res R K → Prop) → Prop) (j : Res R K) (p : L a h j x)
    (only : ∀ w, ways x j w → w (.body z)) : ¬ AE.Way.Means ways (fun y i => L a h i y) := by
  intro m
  obtain ⟨w, hw, hm⟩ := m x j p
  rcases ((fixed k0 L c a h).2 z x).1 (hm _ (only w hw)) with e | e
  · exact ne e
  · exact clean e

/-- **And where another's room is**, by the same argument. -/
theorem step_refuted_room (k0 : K) (L : Law R K) (c : ∀ i, holds k0 L i) (a : R → Bool) (h : List (Round R K)) (x z : R) (ne : x ≠ z)
    (k : K) (nk : k ≠ k0) (own : title (track h (.good k)) = some z) (ways : R → Res R K → (Res R K → Prop) → Prop) (j : Res R K)
    (p : L a h j x) (only : ∀ w, ways x j w → w (.good k)) : ¬ AE.Way.Means ways (fun y i => L a h i y) := by
  intro m
  obtain ⟨w, hw, hm⟩ := m x j p
  have q := ((fixed k0 L c a h).1 k nk x).1 (hm _ (only w hw))
  simp only [opens, own] at q
  rcases q with q | q
  · exact ne (Option.some.inj q).symm
  · cases q

/-- **Whoever gets there may stay.** A room no one has title to becomes its user's, whatever else happened in that round or before, a trespass on the way included. -/
theorem arrival_counts (k0 : K) (L : Law R K) (c : ∀ i, holds k0 L i) (a : R → Bool) (h : List (Round R K)) (g : Round R K) (x : R)
    (k : K) (nk : k ≠ k0) (free : title (track h (.good k)) = none) (u : g (.good k) = .use x) (y : R) :
    L a (g :: h) (.good k) y ↔ y = x := by
  rw [(fixed k0 L c a (g :: h)).1 k nk y, track_cons, u]
  simp [opens, title, free, eq_comm]

end AE.Whole

/-! ## How one comes to be shut in (#76; open question 019)

Take a robot that came to where it is by using every place on some way in, and go through every history. Either the whole way is still its own, or for some place on it:
it was another's already when the robot crossed it, or the robot later let it go or handed it over (`shut_in`). Force adds no further case, since
what others do to a way doesn't end title to it (`kept_or_let_go`). What counts as letting a way go is not settled here: in this model moving on does so only if the
robot's step there is `leave`.

And a right of way that is secure while it is used isn't a small limit on title: where one at a time can use the land, the owner may not use it as long as
the other needs the passage (`passage_takes`). -/

namespace AE.Way

variable {R K : Type}

/-- **A secure passage takes the land.** If one at a time may use a place, and every way of `x`'s to what it may use crosses it, no one else may use it. -/
theorem passage_takes (ways : R → K → (K → Prop) → Prop) (may : R → K → Prop) (m : Means ways may)
    (one : ∀ j y z, may y j → may z j → y = z) (x b : R) (ne : x ≠ b) (k j : K) (p : may x k) (only : ∀ w, ways x k w → w j) : ¬ may b j := by
  intro q
  obtain ⟨w, hw, hm⟩ := m x k p
  exact ne (one j x b (hm j (only w hw)) q)

end AE.Way

namespace AE.Whole

variable {R K : Type} [DecidableEq R]

/-- `x`, in control, let the thing go or handed it over in one of the steps `l`, which came after `r`. -/
def LetGo (x : R) (l r : List (Step R)) : Prop :=
  ∃ l1 s l2, l = l1 ++ s :: l2 ∧ (s = .leave ∨ ∃ z, s = .give z) ∧ ctrl (l2 ++ r) = some x

/-- Title ends only by its holder's own act, whatever others do. -/
theorem kept_or_let_go (x : R) (r : List (Step R)) (e : title r = some x) : ∀ l, title (l ++ r) = some x ∨ LetGo x l r := by
  intro l
  induction l with
  | nil => exact Or.inl e
  | cons g l ih =>
    rcases ih with q | ⟨l1, s, l2, rfl, hs, hc⟩
    · by_cases c : ctrl (l ++ r) = some x
      · cases g with
        | use y => left; simp [title, q]
        | leave => exact Or.inr ⟨[], _, l, rfl, Or.inl rfl, c⟩
        | give z => exact Or.inr ⟨[], _, l, rfl, Or.inr ⟨z, rfl⟩, c⟩
      · left
        cases g with
        | use y => simp [title, q]
        | leave => simp [title, q, c]
        | give z =>
          cases d : ctrl (l ++ r) with
          | none => simp [title, q, d]
          | some y =>
            have n : ¬ x = y := fun h => c (by rw [d, h])
            simp [title, q, d, n]
    · exact Or.inr ⟨g :: l1, s, l2, rfl, hs, hc⟩

/-- One place on the way in: still its own, another's already when it crossed, or let go since. -/
theorem crossed (x : R) (l r : List (Step R)) :
    title (l ++ .use x :: r) = some x ∨ (∃ z, z ≠ x ∧ title r = some z) ∨ LetGo x l (.use x :: r) := by
  cases e : title r with
  | none => exact (kept_or_let_go x (.use x :: r) (by simp [title, e]) l).imp id Or.inr
  | some z =>
    by_cases q : z = x
    · exact (kept_or_let_go x (.use x :: r) (by simp [title, e, q]) l).imp id Or.inr
    · exact Or.inr (Or.inl ⟨z, q, rfl⟩)

/-- **Every way of coming to be shut in.** -/
theorem shut_in (h : List (Round R K)) (x : R) (w : K → Prop)
    (came : ∀ j, w j → ∃ l r, track h (.good j) = l ++ .use x :: r) :
    (∀ j, w j → title (track h (.good j)) = some x) ∨
    ∃ j l r, w j ∧ track h (.good j) = l ++ .use x :: r ∧ ((∃ z, z ≠ x ∧ title r = some z) ∨ LetGo x l (.use x :: r)) := by
  refine Classical.or_iff_not_imp_right.2 fun n j hj => ?_
  obtain ⟨l, r, e⟩ := came j hj
  rcases crossed x l r with q | q
  · rw [e]; exact q
  · exact absurd ⟨j, l, r, hj, e, q⟩ n

end AE.Whole

/-! ## Moving is scarce too (#77; open question 019)

A right to pass, held beside another's title, would have to be a third thing between title and a bare permission. It isn't one.
* Two robots can't both have a secure right to the same place at the same time, whether either of them owns it or not (`at_will_collides`). Shared by turns
  it is consistent (`turns_share`), but that divides the use of the place in time, and nothing here says whose turn is when: that is for agreement.
* One can be shut in where no one owns anything: by others standing still (`ringed`), and where every place is taken no one can move at all, whatever the
  rule (`full_stuck`). A move here needs a place that was empty before; robots that change places all at once are left out.
* Letting a traveller keep the path behind it doesn't protect it: then whoever walks round it once owns the ring (`trail_takes`). -/

namespace AE.Move

variable {R K : Type}

/-- **Rights to pass collide.** If what a robot may use no one else may use at that time (R19, F4), two robots can't both have the right to pass. -/
theorem at_will_collides (may : R → K → Prop) (secure : ∀ j x, may x j → ∀ y, may y j → y = x) (x y : R) (ne : x ≠ y) (j : K) :
    ¬ (may x j ∧ may y j) := fun h => ne (secure j y h.2 x h.1)

/-- By turns two robots can share a place: at each time it is one's alone, and each one's turn always comes again. -/
theorem turns_share (x b : R) : ∃ may : Nat → R → Prop, (∀ t y z, may t y → may t z → y = z) ∧
    (∀ t, ∃ s, t ≤ s ∧ may s x) ∧ ∀ t, ∃ s, t ≤ s ∧ may s b := by
  refine ⟨fun t y => y = if t % 2 = 0 then x else b, fun t y z hy hz => hy.trans hz.symm, fun t => ⟨2 * t, by omega, ?_⟩,
    fun t => ⟨2 * t + 1, by omega, ?_⟩⟩
  · simp
  · simp

/-- From where they stand, each robot stays or goes to a place next to it that was empty. -/
def Moves (next : K → K → Prop) (now later : R → K) : Prop :=
  ∀ x, later x = now x ∨ (next (now x) (later x) ∧ ∀ y, now y ≠ later x)

/-- **Shut in with no one owning anything.** As long as others stand on every place next to it, a robot stays where it is. -/
theorem ringed (next : K → K → Prop) (pos : Nat → R → K) (go : ∀ t, Moves next (pos t) (pos (t + 1))) (x : R)
    (ring : ∀ t k, next (pos 0 x) k → ∃ y, pos t y = k) : ∀ t, pos t x = pos 0 x := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rcases go t x with h | ⟨h, e⟩
    · exact h.trans ih
    · rw [ih] at h
      obtain ⟨y, hy⟩ := ring t _ h
      exact absurd hy (e y)

/-- **Where every place is taken, no one can move**, whatever the rule permits. -/
theorem full_stuck (next : K → K → Prop) (pos : Nat → R → K) (go : ∀ t, Moves next (pos t) (pos (t + 1)))
    (full : ∀ k, ∃ y, pos 0 y = k) : ∀ t, pos t = pos 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    rcases go t x with h | ⟨_, e⟩
    · rw [h, ih]
    · obtain ⟨y, hy⟩ := full (pos (t + 1) x)
      exact absurd (by rw [ih]; exact hy) (e y)

end AE.Move

namespace AE.Whole

variable {R K : Type} [DecidableEq R]

/-- **If walking over open land kept it, one walk round would own the ring**: no one else may then enter any place on it, in or out. -/
theorem trail_takes (h : List (Round R K)) (b : R) (ring : K → Prop)
    (walked : ∀ j, ring j → ∃ l r, track h (.good j) = l ++ .use b :: r ∧ opens title r b ∧ ¬ LetGo b l (.use b :: r)) (j : K) (hj : ring j) (y : R) :
    opens title (track h (.good j)) y ↔ y = b := by
  obtain ⟨l, r, e, o, n⟩ := walked j hj
  have t : title (.use b :: r) = some b := by rcases o with o | o <;> simp [title, o]
  have q := (kept_or_let_go b _ t l).resolve_right n
  simp [opens, e, q, eq_comm]

end AE.Whole

/-! ## A use with an end set by the rule (#78)

"Whoever finds the microphone has it for ten minutes; then it is the next one's." The rule gives priority and exclusivity, and sets them an end. It meets every
condition of #66 but one (`term_start`, `term_settled`, `term_release`, `term_idle`): that a permitted use is its user's alone in the next round too. At the end
of the time anyone may take the thing while the finder still uses it (`term_ends`). So during peaceful use persistence comes from that condition, read as
"a permitted use may go on" (R24), and only after a taking from R21. The count here runs only while the one entitled uses the thing. -/

namespace AE.Settled

variable {R : Type} [DecidableEq R]

/-- Who has the good, and for how many more rounds of its own use. A finder gets `n` more; the count stops while others hold it. -/
def left (n : Nat) : AE.Hist R → Option (R × Nat)
  | [] => none
  | some x :: h => match left n h with
    | none => if n = 0 then none else some (x, n)
    | some (o, k) => if x = o then (if k ≤ 1 then none else some (o, k - 1)) else some (o, k)
  | none :: h => match left n h with
    | none => none
    | some (o, k) => if AE.holder h = some o then none else some (o, k)

/-- The microphone rule: the finder's alone for its time, then open to the next. -/
def term (n : Nat) : Law R := fun h y => ∀ o k, left n h = some (o, k) → y = o

theorem term_start (n : Nat) (y : R) : term n [] y := by intro o k e; cases e

theorem term_settled (n : Nat) (h : AE.Hist R) (x : R) (p : ¬ term n h x) (y : R) : term n (some x :: h) y ↔ term n h y := by
  cases e : left n h with
  | none => exact absurd (by intro o k q; rw [e] at q; cases q) p
  | some s =>
    obtain ⟨o, k⟩ := s
    have ne : x ≠ o := fun q => p (by intro o' k' q'; rw [e] at q'; cases q'; exact q)
    simp [term, left, e, ne]

theorem term_release (n : Nat) (h : AE.Hist R) (x : R) (hh : AE.holder h = some x) (p : term n h x) (y : R) : term n (none :: h) y := by
  cases e : left n h with
  | none => simp [term, left, e]
  | some s =>
    obtain ⟨o, k⟩ := s
    have q : x = o := p o k e
    subst q
    simp [term, left, e, hh]

theorem term_idle (n : Nat) (h : AE.Hist R) (c : ∀ x, AE.holder h = some x → ¬ term n h x) (y : R) : term n (none :: h) y ↔ term n h y := by
  cases e : left n h with
  | none => simp [term, left, e]
  | some s =>
    obtain ⟨o, k⟩ := s
    have q : ¬ AE.holder h = some o := fun q => c o q (by intro o' k' q'; rw [e] at q'; cases q'; rfl)
    simp [term, left, e, q]

/-- While its time runs it is the finder's alone. -/
theorem term_alone (n : Nat) (h : AE.Hist R) (o : R) (k : Nat) (e : left n h = some (o, k)) (y : R) : term n h y ↔ y = o :=
  ⟨fun p => p o k e, fun q o' k' e' => by rw [e] at e'; cases e'; exact q⟩

theorem left_run (n : Nat) (x : R) : ∀ i, i < n → left n (List.replicate (i + 1) (some x)) = some (x, n - i) := by
  intro i
  induction i with
  | zero => intro h; simp [left, show n ≠ 0 by omega]
  | succ i ih =>
    intro h
    have q := ih (by omega)
    rw [List.replicate_succ, left, q]
    simp only [ite_true]
    rw [ite_eq_right (by omega)]
    congr 2

/-- When its time is up, anyone may take it, though the finder is still using it: the one condition of #66 that fails. -/
theorem term_ends (n : Nat) (x y : R) (ne : y ≠ x) :
    term n (List.replicate n (some x)) x ∧ term n (List.replicate (n + 1) (some x)) y ∧
      ¬ ∀ h x, term n h x → ∀ y : R, term n (some x :: h) y ↔ y = x := by
  have a : term n (List.replicate n (some x)) x := by
    cases n with
    | zero => exact term_start 0 x
    | succ m => intro o k e; rw [left_run (m + 1) x m (by omega)] at e; cases e; rfl
  have b : term n (List.replicate (n + 1) (some x)) y := by
    intro o k e
    cases n with
    | zero => simp [left] at e
    | succ m =>
      rw [List.replicate_succ, left, left_run (m + 1) x m (by omega)] at e
      simp at e
  exact ⟨a, b, fun c => ne ((c _ x a y).1 b)⟩

end AE.Settled

/-! ## Why a permitted use may go on (#79)

A proposal is an act, and an act takes as long as it takes. If a justified rule permits every act of proposing it that may be begun (publicity with R17), and what it
permits no one may stop (R19), then whoever may take a thing up to argue from it may finish, however long that is (`Acts`). It is enough to ask this of acts counted from
the taking up: with R21 it gives that a permitted use may go on (`acts_iff`), and so first possession (`acts_unique`). A rule with an end permits the acts that fit
and cuts off the others, whatever the end is (`term_short`, `term_cuts`).

Apart from that, the two rules differ in whose agreement it takes to get the other's result. Under title one robot's letting go is enough for a thing to change hands when its time
is up (`end_by_one`). Where the rule sets the end, whoever wants to go on needs every other robot to hold back, since any one of them may take the thing and shut it out (`going_on_needs_all`). -/

namespace AE.Settled

variable {R : Type}

/-- Whoever may take the thing up may go on with it alone for as long as its act lasts. -/
def Acts (L : Law R) : Prop := ∀ h x, AE.holder h ≠ some x → L h x → ∀ len y, L (List.replicate (len + 1) (some x) ++ h) y ↔ y = x

/-- The rounds so far, split where `x`'s present use began. -/
theorem run (x : R) : ∀ h : AE.Hist R, ∃ k h', h = List.replicate k (some x) ++ h' ∧ AE.holder h' ≠ some x := by
  intro h
  induction h with
  | nil => exact ⟨0, [], rfl, by simp [AE.holder]⟩
  | cons g h ih =>
    by_cases e : g = some x
    · obtain ⟨k, h', rfl, n⟩ := ih
      exact ⟨k + 1, h', by simp [List.replicate_succ, e], n⟩
    · exact ⟨0, g :: h, rfl, by simpa [AE.holder] using e⟩

/-- A use that began against the rule doesn't come to be permitted by going on. -/
theorem run_settled (L : Law R) (settled : ∀ h x, ¬ L h x → ∀ y, L (some x :: h) y ↔ L h y) (x : R) (h : AE.Hist R) (n : ¬ L h x) :
    ∀ k, ¬ L (List.replicate k (some x) ++ h) x := by
  intro k
  induction k with
  | zero => exact n
  | succ k ih => rw [List.replicate_succ, List.cons_append, settled _ x ih x]; exact ih

/-- **Every act may be finished exactly when a permitted use may go on.** -/
theorem acts_iff (L : Law R) (settled : ∀ h x, ¬ L h x → ∀ y, L (some x :: h) y ↔ L h y) :
    Acts L ↔ ∀ h x, L h x → ∀ y, L (some x :: h) y ↔ y = x := by
  constructor
  · intro acts h x p y
    obtain ⟨k, h', rfl, n⟩ := run x h
    have p' : L h' x := Classical.byContradiction fun q => run_settled L settled x h' q k p
    exact acts h' x n p' k y
  · intro use h x _ p len
    induction len with
    | zero => exact use h x p
    | succ len ih =>
      intro y
      rw [List.replicate_succ, List.cons_append]
      exact use _ x ((ih x).2 rfl) y

variable [DecidableEq R]

/-- So title needs no condition that says a use goes on. -/
theorem acts_unique (L : Law R) (start : ∀ y, L [] y) (acts : Acts L) (settled : ∀ h x, ¬ L h x → ∀ y, L (some x :: h) y ↔ L h y)
    (release : ∀ h x, AE.holder h = some x → L h x → ∀ y, L (none :: h) y)
    (idle : ∀ h, (∀ x, AE.holder h = some x → ¬ L h x) → ∀ y, L (none :: h) y ↔ L h y) : ∀ h y, L h y ↔ possession h y :=
  settled_unique L ⟨start, (acts_iff L settled).1 acts, settled, release, idle⟩

/-- A rule with an end lets every act finish that fits into its time. -/
theorem term_short (n : Nat) (x : R) (i : Nat) (hi : i < n) (y : R) : term n (List.replicate (i + 1) (some x)) y ↔ y = x :=
  term_alone n _ x _ (left_run n x i hi) y

/-- **And cuts off a longer one, wherever the end is set.** -/
theorem term_cuts (n : Nat) (x y : R) (ne : y ≠ x) : ¬ Acts (term (R := R) n) := fun acts =>
  (term_ends n x y ne).2.2 ((acts_iff _ (term_settled n)).1 acts)

/-- Under title, the holder alone can see to it that the thing is open once `n` rounds are up. -/
theorem end_by_one (n : Nat) (x y : R) : possession (none :: List.replicate (n + 1) (some x)) y := by
  have e : ∀ n, AE.r (List.replicate (n + 1) (some x)) = some x := by
    intro n
    induction n with
    | zero => simp [AE.r]
    | succ n ih => rw [List.replicate_succ, AE.r, ih]; simp
  have p := possession_settled.release (List.replicate (n + 1) (some x)) x (by simp [List.replicate_succ, AE.holder])
    (Or.inl (e n)) y
  exact p

/-- Under an end set by the rule, any other robot can shut out the one that wants to go on. -/
theorem going_on_needs_all (n : Nat) (pos : 0 < n) (x y : R) (ne : y ≠ x) :
    term n (List.replicate (n + 1) (some x)) y ∧ ¬ term n (some y :: List.replicate (n + 1) (some x)) x := by
  refine ⟨(term_ends n x y ne).2.1, fun p => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : left (m + 1) (List.replicate (m + 1 + 1) (some x)) = none := by
    rw [List.replicate_succ, left, left_run (m + 1) x m (by omega)]
    simp
  exact ne (p y (m + 1) (by rw [left, e]; simp)).symm

end AE.Settled

/-! ## Title to a use (#80; open question 019)

So far whoever used a thing first had the whole of it. Here a thing has several uses, and one robot's use bars some of another's: `bars u v` says that while `u` goes on no one
else can begin `v`. Walking a path doesn't bar others from walking it; a wall across it does. Three conditions, read for uses and not for things:
* a permitted use may go on until its user lets it go (R24);
* what it bars, no one else may begin (R19, F4);
* what no one's standing use bars is open (R5, open start).
A forbidden act adds nothing to what stands (R21, in `stand`). They fix one rule (`scope_unique`), and it meets them (`may_meets`). Where every use bars every other it is whole title
(`whole_title`); where none does, as with copies, nothing can be owned (`nothing_barred`).

For a path it gives Hoppe's village (2011, pp. 4, 7). Many may have a right to pass at once (`many_pass`); no one may close the path on one who walked it and hasn't let it go
(`never_closed`); whoever takes the path over takes it subject to those rights, and may keep strangers out (`keep_subject`). Walking round someone stops no one else from walking
(`walk_takes_nothing`), though it does keep others from closing the place, so `trail_takes` holds only where walking takes the whole place. The price is in `never_closed` too: one walk, never let go, keeps a place from being closed for good. -/

namespace AE.Scope

variable {R U : Type}

inductive Ev (R U : Type) where
  | use (x : R) (u : U)
  | leave (x : R) (u : U)

/-- After the events so far, newest first: may this robot begin, or go on with, this use? -/
abbrev Law (R U : Type) := List (Ev R U) → R → U → Prop

/-- The uses taken up by permission and not let go since. -/
def stand (L : Law R U) : Law R U
  | [], _, _ => False
  | .use x u :: h, y, v => stand L h y v ∨ (y = x ∧ v = u ∧ L h x u)
  | .leave x u :: h, y, v => stand L h y v ∧ ¬ (y = x ∧ v = u)

structure Conditions (bars : U → U → Prop) (L : Law R U) : Prop where
  goOn : ∀ h y v, stand L h y v → L h y v
  secure : ∀ h y v z w, stand L h z w → bars w v → z ≠ y → ¬ stand L h y v → ¬ L h y v
  opened : ∀ h y v, (∀ z w, stand L h z w → bars w v → z = y) → L h y v

/-- What stands under first use, use by use. -/
def S (bars : U → U → Prop) : Law R U
  | [], _, _ => False
  | .use x u :: h, y, v => S bars h y v ∨ (y = x ∧ v = u ∧ (S bars h x u ∨ ∀ z w, S bars h z w → bars w u → z = x))
  | .leave x u :: h, y, v => S bars h y v ∧ ¬ (y = x ∧ v = u)

/-- **First use, use by use**: one's own standing uses, and whatever no one else's bars. -/
def may (bars : U → U → Prop) : Law R U := fun h y v => S bars h y v ∨ ∀ z w, S bars h z w → bars w v → z = y

theorem stand_may (bars : U → U → Prop) : ∀ h (y : R) v, stand (may bars) h y v ↔ S bars h y v := by
  intro h
  induction h with
  | nil => intro y v; exact Iff.rfl
  | cons e h ih =>
    intro y v
    cases e with
    | use x u => simp only [stand, S, ih y v, may]
    | leave x u => simp only [stand, S, ih y v]

theorem may_meets (bars : U → U → Prop) : Conditions bars (may (R := R) bars) where
  goOn h y v s := Or.inl ((stand_may bars h y v).1 s)
  secure h y v z w s b ne n p := by
    rcases p with p | p
    · exact n ((stand_may bars h y v).2 p)
    · exact ne (p z w ((stand_may bars h z w).1 s) b)
  opened h y v o := Or.inr fun z w s b => o z w ((stand_may bars h z w).2 s) b

theorem law_of (bars : U → U → Prop) (L : Law R U) (c : Conditions bars L) (h : List (Ev R U)) (y : R) (v : U) :
    L h y v ↔ stand L h y v ∨ ∀ z w, stand L h z w → bars w v → z = y := by
  constructor
  · intro p
    refine Classical.or_iff_not_imp_left.2 fun n z w s b => ?_
    exact Classical.byContradiction fun ne => c.secure h y v z w s b ne n p
  · rintro (p | p)
    · exact c.goOn h y v p
    · exact c.opened h y v p

/-- **The three conditions fix the rule**, for every relation of barring and every history. -/
theorem scope_unique (bars : U → U → Prop) (L : Law R U) (c : Conditions bars L) : ∀ h y v, L h y v ↔ may bars h y v := by
  have s : ∀ h y v, stand L h y v ↔ S bars h y v := by
    intro h
    induction h with
    | nil => intro y v; exact Iff.rfl
    | cons e h ih =>
      intro y v
      cases e with
      | use x u => simp only [stand, S, law_of bars L c h x u, ih]
      | leave x u => simp only [stand, S, ih]
  intro h y v
  simp only [law_of bars L c h y v, may, s]

/-- Where every use bars every other, at most one robot has any standing. -/
theorem one_stands (bars : U → U → Prop) (all : ∀ u v, bars u v) : ∀ h (x y : R) u v, S bars h x u → S bars h y v → x = y := by
  intro h
  induction h with
  | nil => intro x y u v p; exact p.elim
  | cons e h ih =>
    intro x y u v p q
    cases e with
    | leave z w => exact ih x y u v p.1 q.1
    | use z w =>
      have k : ∀ a t, S bars h a t → (S bars h z w ∨ ∀ b s, S bars h b s → bars s w → b = z) → a = z :=
        fun a t pa o => o.elim (fun o => ih a z t w pa o) fun o => o a t pa (all t w)
      rcases p with p | ⟨rfl, _, o⟩
      · rcases q with q | ⟨rfl, _, o⟩
        · exact ih x y u v p q
        · exact k x u p o
      · rcases q with q | ⟨rfl, _, _⟩
        · exact (k y v q o).symm
        · rfl

/-- **Then title is whole**: the one with a standing use has the thing for every use, alone. -/
theorem whole_title (bars : U → U → Prop) (all : ∀ u v, bars u v) (h : List (Ev R U)) (x : R) (u : U) (s : S bars h x u) (y : R) (v : U) :
    may bars h y v ↔ y = x := by
  constructor
  · rintro (p | p)
    · exact one_stands bars all h y x v u p s
    · exact (p x u s (all u v)).symm
  · rintro rfl
    exact Or.inr fun z w q _ => one_stands bars all h z y w u q s

/-- Where no use bars another, as with copies, everything is always open. -/
theorem nothing_barred (bars : U → U → Prop) (none : ∀ u v, ¬ bars u v) (h : List (Ev R U)) (y : R) (v : U) : may bars h y v :=
  Or.inr fun _ w _ b => absurd b (none w v)

/-- What was taken up by permission stays permitted until its own user lets it go, whatever others do. -/
theorem goes_on (bars : U → U → Prop) (h : List (Ev R U)) (x : R) (u : U) (s : S bars h x u) :
    ∀ l : List (Ev R U), Ev.leave x u ∉ l → S bars (l ++ h) x u ∧ may bars (l ++ h) x u := by
  intro l n
  have k : S bars (l ++ h) x u := by
    induction l with
    | nil => exact s
    | cons e l ih =>
      have q := ih fun m => n (List.mem_cons_of_mem _ m)
      cases e with
      | use y v => exact Or.inl q
      | leave y v => exact ⟨q, fun ⟨a, b⟩ => n (by subst a; subst b; exact List.mem_cons_self ..)⟩
  exact ⟨k, Or.inl k⟩

/-- Walking a path, looking after it and running it, closing it. -/
inductive Path where
  | pass | keep | close

/-- Walking bars only closing. Whoever keeps the path may refuse newcomers. Closing bars everything. -/
def blocks : Path → Path → Prop
  | .pass, .close => True
  | .pass, _ => False
  | .keep, _ => True
  | .close, _ => True

/-- While one robot may pass, no other has closed the path. -/
theorem apart : ∀ h (x y : R), S blocks h x .pass → S blocks h y .close → y = x := by
  intro h
  induction h with
  | nil => intro x y p; exact p.elim
  | cons e h ih =>
    intro x y p q
    cases e with
    | leave z w => exact ih x y p.1 q.1
    | use z w =>
      rcases p with p | ⟨rfl, e1, o⟩
      · rcases q with q | ⟨rfl, e2, o⟩
        · exact ih x y p q
        · rcases o with o | o
          · exact ih x y p (by rw [e2]; exact o)
          · exact (o x .pass p (by rw [← e2]; trivial)).symm
      · rcases q with q | ⟨rfl, e2, _⟩
        · rcases o with o | o
          · exact ih x y (by rw [e1]; exact o) q
          · exact o y .close q trivial
        · rfl

/-- **No one may close the path on a robot that walked it and hasn't let it go**, and it may go on walking it. -/
theorem never_closed (h : List (Ev R Path)) (x y : R) (ne : y ≠ x) (s : S blocks h x .pass) (l : List (Ev R Path)) (n : Ev.leave x .pass ∉ l) :
    may blocks (l ++ h) x .pass ∧ ¬ may blocks (l ++ h) y .close := by
  have k := goes_on blocks h x .pass s l n
  refine ⟨k.2, ?_⟩
  rintro (p | p)
  · exact ne (apart (l ++ h) x y k.1 p)
  · exact ne (p x .pass k.1 trivial).symm

/-- Rights to pass don't collide: after two have walked an open path each may go on. -/
theorem many_pass (x y : R) : S blocks [.use y .pass, .use x .pass] x .pass ∧ S blocks [.use y .pass, .use x .pass] y .pass := by
  have a : S blocks [Ev.use x .pass] x .pass := Or.inr ⟨rfl, rfl, Or.inr fun _ _ s _ => s.elim⟩
  refine ⟨Or.inl a, Or.inr ⟨rfl, rfl, Or.inr fun z w s b => ?_⟩⟩
  rcases s with s | ⟨_, rfl, _⟩
  · exact s.elim
  · exact b.elim

/-- **Hoppe's village.** `x` walks an open path, then `o` takes it over. `o` may, `x` goes on walking it, a stranger may not, and `o` may not close it. -/
theorem keep_subject (x o z : R) (zx : z ≠ x) (zo : z ≠ o) (ox : o ≠ x) :
    may blocks [Ev.use x .pass] o .keep ∧ may blocks [.use o .keep, .use x .pass] x .pass ∧
      ¬ may blocks [.use o .keep, .use x .pass] z .pass ∧ ¬ may blocks [.use o .keep, .use x .pass] o .close := by
  have a : S blocks [Ev.use x .pass] x .pass := Or.inr ⟨rfl, rfl, Or.inr fun _ _ s _ => s.elim⟩
  have b : may blocks [Ev.use x .pass] o .keep := by
    refine Or.inr fun y w s t => ?_
    rcases s with s | ⟨_, rfl, _⟩
    · exact s.elim
    · exact t.elim
  have c : S blocks [.use o .keep, .use x .pass] o .keep := Or.inr ⟨rfl, rfl, b⟩
  refine ⟨b, Or.inl (Or.inl a), ?_, fun p => (never_closed _ x o ox a [.use o .keep] (by simp)).2 p⟩
  rintro (p | p)
  · rcases p with (p | ⟨q, _, _⟩) | ⟨_, q, _⟩
    · exact p
    · exact zx q
    · cases q
  · exact zo (p o .keep c trivial).symm

/-- **A walk round shuts no one out**: where others have only walked, everyone may walk. What others lose by it is closing the place (`never_closed`). -/
theorem walk_takes_nothing (h : List (Ev R Path)) (only : ∀ z w, S blocks h z w → w = .pass) (y : R) : may blocks h y .pass :=
  Or.inr fun z w s b => by rw [only z w s] at b; exact b.elim

end AE.Scope

/-! ## When has someone let go? (#81; C7)

So far a round in which nobody uses a thing was the holder letting it go. Here not using it and giving it up are two events: `idle` and `quit x`. A *criterion* `C` says after which
histories one more idle round ends a title. Carson's occupancy rule is `unused n` (so many idle rounds), and "only an express act" is the criterion that never holds.

For every criterion exactly one rule meets the other conditions (`lapse_unique`, `lapse_meets`), so those conditions don't choose between them. Two things limit the choice:
* a wrongful taker's use can't count as the owner's neglect, or force moves title (`neglect_moves`, R21);
* an act of arguing has pauses. Every act can be finished, pauses included, exactly when no title ends by idling (`finish_iff`). A fixed time lets those finish whose pauses fit
  (`short_pause`) and cuts off others, whatever the time (`unused_cuts`). So if no pause is the longest, only an express act ends a title (`express_only`).

The price is `dead_hand`: what nobody gives up stays closed, though its owner never comes back. And letting others in for the meantime is no way out: under R24 whoever is let in shuts the
owner out (`let_in`). That holds for a borrower and a tenant as well, so R24 needs to say whose permission it speaks of. -/

namespace AE.Lapse

variable {R : Type}

inductive Ev (R : Type) where
  | use (x : R)
  | idle
  | quit (x : R)

/-- After the events so far, newest first: who may use the thing next. -/
abbrev Law (R : Type) := List (Ev R) → R → Prop

structure Conditions (C : List (Ev R) → Prop) (L : Law R) : Prop where
  start : ∀ y, L [] y
  use : ∀ h x, L h x → ∀ y, L (.use x :: h) y ↔ y = x
  settled : ∀ h x, ¬ L h x → ∀ y, L (.use x :: h) y ↔ L h y
  quit : ∀ h x, L h x → ∀ y, L (.quit x :: h) y
  noQuit : ∀ h x, ¬ L h x → ∀ y, L (.quit x :: h) y ↔ L h y
  lapse : ∀ h, C h → ∀ y, L (.idle :: h) y
  pause : ∀ h, ¬ C h → ∀ y, L (.idle :: h) y ↔ L h y

/-- The rule a criterion gives. -/
def law (C : List (Ev R) → Prop) : Law R
  | [], _ => True
  | .use x :: h, y => (law C h x ∧ y = x) ∨ (¬ law C h x ∧ law C h y)
  | .quit x :: h, y => law C h x ∨ law C h y
  | .idle :: h, y => C h ∨ law C h y

theorem lapse_meets (C : List (Ev R) → Prop) : Conditions C (law C) where
  start _ := trivial
  use h x p y := by simp [law, p]
  settled h x p y := by simp [law, p]
  quit h x p y := Or.inl p
  noQuit h x p y := by simp [law, p]
  lapse h c y := Or.inl c
  pause h c y := by simp [law, c]

/-- **One rule for each criterion**, whatever the criterion. -/
theorem lapse_unique (C : List (Ev R) → Prop) (L : Law R) (c : Conditions C L) : ∀ h y, L h y ↔ law C h y := by
  intro h
  induction h with
  | nil => intro y; exact ⟨fun _ => trivial, fun _ => c.start y⟩
  | cons e h ih =>
    intro y
    cases e with
    | use x =>
      by_cases p : L h x
      · rw [c.use h x p y, (lapse_meets C).use h x ((ih x).1 p) y]
      · rw [c.settled h x p y, (lapse_meets C).settled h x (fun q => p ((ih x).2 q)) y]; exact ih y
    | quit x =>
      by_cases p : L h x
      · exact ⟨fun _ => Or.inl ((ih x).1 p), fun _ => c.quit h x p y⟩
      · rw [c.noQuit h x p y, (lapse_meets C).noQuit h x (fun q => p ((ih x).2 q)) y]; exact ih y
    | idle =>
      by_cases p : C h
      · exact ⟨fun _ => Or.inl p, fun _ => c.lapse h p y⟩
      · rw [c.pause h p y, (lapse_meets C).pause h p y]; exact ih y

/-- Whoever may take the thing up has it alone until it gives it up itself, however long it pauses and whatever others do. -/
def Finish (L : Law R) : Prop := ∀ h x, L h x → ∀ l, Ev.quit x ∉ l → ∀ y, L (l ++ .use x :: h) y ↔ y = x

/-- No title ends by idling. -/
def NeverIdle (L : Law R) : Prop := ∀ h x, (∀ y, L h y ↔ y = x) → ∀ y, L (.idle :: h) y ↔ y = x

/-- The thing is open, or it is one robot's alone. -/
theorem open_or_one (C : List (Ev R) → Prop) : ∀ h, (∀ y, law C h y) ∨ ∃ x, ∀ y, law C h y ↔ y = x := by
  intro h
  induction h with
  | nil => exact Or.inl fun _ => trivial
  | cons e h ih =>
    cases e with
    | use x =>
      by_cases p : law C h x
      · exact Or.inr ⟨x, (lapse_meets C).use h x p⟩
      · have s := (lapse_meets C).settled h x p
        exact ih.elim (fun o => absurd (o x) p) fun ⟨z, o⟩ => Or.inr ⟨z, fun y => (s y).trans (o y)⟩
    | quit x =>
      by_cases p : law C h x
      · exact Or.inl fun _ => Or.inl p
      · have s := (lapse_meets C).noQuit h x p
        exact ih.elim (fun o => absurd (o x) p) fun ⟨z, o⟩ => Or.inr ⟨z, fun y => (s y).trans (o y)⟩
    | idle =>
      by_cases p : C h
      · exact Or.inl fun _ => Or.inl p
      · have s := (lapse_meets C).pause h p
        exact ih.elim (fun o => Or.inl fun y => (s y).2 (o y)) fun ⟨z, o⟩ => Or.inr ⟨z, fun y => (s y).trans (o y)⟩

/-- Every title began with a permitted use, and its holder hasn't given it up since. -/
theorem title_from (C : List (Ev R) → Prop) (two : ∀ x : R, ∃ y, y ≠ x) (x : R) : ∀ h, (∀ y, law C h y ↔ y = x) →
    ∃ l h', h = l ++ .use x :: h' ∧ law C h' x ∧ Ev.quit x ∉ l := by
  obtain ⟨w, ne⟩ := two x
  intro h
  induction h with
  | nil => intro o; exact absurd ((o w).1 trivial) ne
  | cons e h ih =>
    intro o
    cases e with
    | use z =>
      by_cases p : law C h z
      · have e := (o z).1 (((lapse_meets C).use h z p z).2 rfl)
        subst e
        exact ⟨[], h, rfl, p, by simp⟩
      · obtain ⟨l, h', rfl, q, n⟩ := ih fun y => ((lapse_meets C).settled h z p y).symm.trans (o y)
        exact ⟨.use z :: l, h', rfl, q, by simp [n]⟩
    | quit z =>
      by_cases p : law C h z
      · exact absurd ((o w).1 (Or.inl p)) ne
      · have k : ∀ y, law C h y ↔ y = x := fun y => ((lapse_meets C).noQuit h z p y).symm.trans (o y)
        obtain ⟨l, h', rfl, q, n⟩ := ih k
        refine ⟨.quit z :: l, h', rfl, q, fun m => ?_⟩
        rcases List.mem_cons.1 m with m | m
        · cases m; exact p ((k x).2 rfl)
        · exact n m
    | idle =>
      by_cases c : C h
      · exact absurd ((o w).1 (Or.inl c)) ne
      · obtain ⟨l, h', rfl, q, n⟩ := ih fun y => ((lapse_meets C).pause h c y).symm.trans (o y)
        exact ⟨.idle :: l, h', rfl, q, by simp [n]⟩

/-- If no title ends by idling, only its holder's giving it up ends one. -/
theorem stays (C : List (Ev R) → Prop) (n : NeverIdle (law C)) (x : R) (h : List (Ev R)) (o : ∀ y, law C h y ↔ y = x) :
    ∀ l : List (Ev R), Ev.quit x ∉ l → ∀ y, law C (l ++ h) y ↔ y = x := by
  intro l
  induction l with
  | nil => intro _; exact o
  | cons e l ih =>
    intro m y
    have i := ih fun k => m (List.mem_cons_of_mem _ k)
    cases e with
    | idle => exact n _ x i y
    | use z =>
      by_cases p : law C (l ++ h) z
      · have e := (i z).1 p; subst e; exact (lapse_meets C).use _ z p y
      · exact ((lapse_meets C).settled _ z p y).trans (i y)
    | quit z =>
      have q : ¬ law C (l ++ h) z := fun p => m (by rw [(i z).1 p]; exact List.mem_cons_self ..)
      exact ((lapse_meets C).noQuit _ z q y).trans (i y)

/-- **Every act may be finished, pauses included, exactly when no title ends by idling.** -/
theorem finish_iff (C : List (Ev R) → Prop) (two : ∀ x : R, ∃ y, y ≠ x) : Finish (law C) ↔ NeverIdle (law C) := by
  constructor
  · intro f h x o y
    obtain ⟨l, h', rfl, p, n⟩ := title_from C two x h o
    exact f h' x p (.idle :: l) (by simp [n]) y
  · intro n h x p l m
    exact stays C n x _ ((lapse_meets C).use h x p) l m

/-- **Only an express act**: if no title ends by idling, the rule is the one whose criterion never holds. -/
theorem express_only (C : List (Ev R) → Prop) (n : NeverIdle (law C)) : ∀ h y, law C h y ↔ law (fun _ => False) h y := by
  refine lapse_unique _ _ ⟨fun _ => trivial, (lapse_meets C).use, (lapse_meets C).settled, (lapse_meets C).quit, (lapse_meets C).noQuit, fun _ f => f.elim, fun h _ y => ?_⟩
  rcases open_or_one C h with o | ⟨x, o⟩
  · exact ⟨fun _ => o y, fun p => Or.inr p⟩
  · exact (n h x o y).trans (o y).symm

/-- Idle rounds just past. -/
def idles : List (Ev R) → Nat
  | .idle :: h => idles h + 1
  | _ => 0

/-- Occupancy and use: after `n` idle rounds one more opens the thing. -/
def unused (n : Nat) : List (Ev R) → Prop := fun h => n ≤ idles h

theorem idles_run (x : R) (h : List (Ev R)) : ∀ k, idles (List.replicate k .idle ++ .use x :: h) = k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, idles, ih]

/-- A pause that fits keeps the thing its user's. -/
theorem short_pause (n : Nat) (h : List (Ev R)) (x : R) (p : law (unused n) h x) : ∀ k, k ≤ n → ∀ y, law (unused n) (List.replicate k .idle ++ .use x :: h) y ↔ y = x := by
  intro k
  induction k with
  | zero => intro _ y; exact (lapse_meets _).use h x p y
  | succ k ih =>
    intro le y
    rw [List.replicate_succ, List.cons_append, (lapse_meets _).pause _ (by unfold unused; rw [idles_run]; omega) y]
    exact ih (by omega) y

/-- **And a longer one loses it, whatever the time.** -/
theorem unused_cuts (n : Nat) (x y : R) (ne : y ≠ x) : law (unused n) (List.replicate (n + 1) .idle ++ [.use x]) y ∧ ¬ Finish (law (R := R) (unused n)) := by
  have a : law (unused n) (List.replicate (n + 1) .idle ++ [.use x]) y := by
    rw [List.replicate_succ, List.cons_append]
    exact Or.inl (by unfold unused; rw [idles_run]; exact Nat.le_refl n)
  exact ⟨a, fun f => ne ((f [] x trivial _ (by simp) y).1 a)⟩

/-- **Counting a wrongful taker's use as the owner's neglect lets force move title.** Suppose that `n` rounds of another's use open the thing. Then a forbidden use changed what is
permitted, so the rule isn't settled. -/
theorem neglect_moves (L : Law R) (x y : R) (ne : y ≠ x) (h : List (Ev R)) (o : ∀ z, L h z ↔ z = x) (n : Nat) (gone : L (List.replicate n (.use y) ++ h) y) :
    ¬ ∀ h x, ¬ L h x → ∀ y, L (.use x :: h) y ↔ L h y := by
  intro s
  induction n with
  | zero => exact ne ((o y).1 gone)
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append] at gone
    by_cases p : L (List.replicate n (.use y) ++ h) y
    · exact ih p
    · exact p ((s _ y p y).1 gone)

/-- **What nobody gives up stays closed.** Where only an express act ends a title, an owner that never acts again bars everyone else for good. -/
theorem dead_hand (x : R) (h : List (Ev R)) (o : ∀ y, law (fun _ => False) h y ↔ y = x) (l : List (Ev R)) (n : Ev.quit x ∉ l) (y : R) :
    law (fun _ => False) (l ++ h) y ↔ y = x :=
  stays _ (fun h _ o y => ((lapse_meets _).pause h id y).trans (o y)) x h o l n y

/-- **Whoever is let in shuts the owner out**: for a use in the meantime, a loan or a lease, if R24 covers a use permitted by another's leave. -/
theorem let_in (L : Law R) (use : ∀ h x, L h x → ∀ y, L (.use x :: h) y ↔ y = x) (h : List (Ev R)) (x y : R) (ne : x ≠ y) (leave : L h y) : ¬ L (.use y :: h) x :=
  fun p => ne ((use h y leave x).1 p)

end AE.Lapse

/-! ## A use by another's leave (#82; open question 020)

R24 says that a permitted use may go on until its user lets go. Read of every permission it leaves no room for leave: nobody could ever be let near another's body, even with its
consent (`consent_needs_leave`), and whoever is lent a thing has it for good (`let_in`, #81). So two things are told apart: `own`, who decides about a thing, and `may`, who may use it
now. A use in one's own right goes on until one lets go. A use by leave goes on until its user lets go or the one who gave leave ends it.

With that, the conditions fix one rule for lending (`loan_unique`, `loan_meets`). Title never moves by a loan (`own_stays`). Only the two of them can end one (`guest_goes_on`). And
leaving every loan out of a history takes a permission from nobody but the lender, who can have it back at will (`loan_costs_lender_only`): so whoever is sent away is where it would
have been without the loan. That isn't so of a time limit set by the rule (#78), which ends what its user had without anyone's leave. -/

namespace AE.Loan

variable {R : Type}

/-- **Without leave, no consent.** If a robot may always use its own body, and whoever is permitted a use has it alone until it lets go, then no one else is ever permitted to use that
body, whatever its robot has agreed to. -/
theorem consent_needs_leave {E : Type} (use : R → E) (L : List E → R → Prop) (x : R) (body : ∀ h, L h x) (goOn : ∀ h y, L h y → ∀ z, L (use y :: h) z ↔ z = y) (h : List E) (y : R)
    (ne : y ≠ x) : ¬ L h y :=
  fun p => ne ((goOn h y p x).1 (body _)).symm

inductive Ev (R : Type) where
  | use (x : R)
  | quit (x : R)
  | lend (x y : R)
  | fetch (x : R)

/-- Its owner, if it has one, and whom the owner has let in. -/
abbrev State (R : Type) := Option (R × Option R)

variable [DecidableEq R]

def step : Ev R → State R → State R
  | .use z, none => some (z, none)
  | .use _, some s => some s
  | .quit _, none => none
  | .quit z, some (o, g) => if z = o then none else if g = some z then some (o, none) else some (o, g)
  | .lend _ _, none => none
  | .lend x y, some (o, g) => if x = o ∧ y ≠ o then some (o, some y) else some (o, g)
  | .fetch _, none => none
  | .fetch x, some (o, g) => if x = o then some (o, none) else some (o, g)

def st : List (Ev R) → State R
  | [] => none
  | e :: h => step e (st h)

def ownS : State R → R → Prop
  | none, _ => True
  | some (o, _), y => y = o

def mayS : State R → R → Prop
  | none, _ => True
  | some (o, none), y => y = o
  | some (_, some g), y => y = g

/-- Who decides about the thing: its owner, or anyone while it is open. -/
def own (h : List (Ev R)) (y : R) : Prop := ownS (st h) y
/-- Who may use it now. -/
def may (h : List (Ev R)) (y : R) : Prop := mayS (st h) y

/-- `O h y`: the thing is `y`'s to decide about. `U h y`: `y` may use it. -/
structure Conditions (O U : List (Ev R) → R → Prop) : Prop where
  start : ∀ y, O [] y ∧ U [] y
  /- R19, R24: a use in one's own right is one's alone, and may go on -/
  use : ∀ h x, O h x → U h x → ∀ y, (O (.use x :: h) y ↔ y = x) ∧ (U (.use x :: h) y ↔ y = x)
  /- a use by leave settles nothing, and neither does a forbidden one (R21) -/
  other : ∀ h x, ¬ (O h x ∧ U h x) → ∀ y, (O (.use x :: h) y ↔ O h y) ∧ (U (.use x :: h) y ↔ U h y)
  /- an owner may let another in -/
  lend : ∀ h x y, (∀ z, O h z ↔ z = x) → y ≠ x → ∀ z, (O (.lend x y :: h) z ↔ z = x) ∧ (U (.lend x y :: h) z ↔ z = y)
  /- and end it -/
  fetch : ∀ h x, (∀ z, O h z ↔ z = x) → ∀ z, (O (.fetch x :: h) z ↔ z = x) ∧ (U (.fetch x :: h) z ↔ z = x)
  noLend : ∀ h x y, ¬ ((∀ z, O h z ↔ z = x) ∧ y ≠ x) → ∀ z, (O (.lend x y :: h) z ↔ O h z) ∧ (U (.lend x y :: h) z ↔ U h z)
  noFetch : ∀ h x, ¬ (∀ z, O h z ↔ z = x) → ∀ z, (O (.fetch x :: h) z ↔ O h z) ∧ (U (.fetch x :: h) z ↔ U h z)
  /- R5: an owner that lets go leaves the thing open; a guest that does leaves it to the owner -/
  quit : ∀ h x, O h x → ∀ z, O (.quit x :: h) z ∧ U (.quit x :: h) z
  back : ∀ h x, ¬ O h x → U h x → ∀ z, (O (.quit x :: h) z ↔ O h z) ∧ (U (.quit x :: h) z ↔ O h z)
  noQuit : ∀ h x, ¬ O h x → ¬ U h x → ∀ z, (O (.quit x :: h) z ↔ O h z) ∧ (U (.quit x :: h) z ↔ U h z)

/-- **One rule for lending.** -/
theorem loan_unique (O U O' U' : List (Ev R) → R → Prop) (c : Conditions O U) (d : Conditions O' U') : ∀ h y, (O h y ↔ O' h y) ∧ (U h y ↔ U' h y) := by
  intro h
  induction h with
  | nil => intro y; exact ⟨⟨fun _ => (d.start y).1, fun _ => (c.start y).1⟩, ⟨fun _ => (d.start y).2, fun _ => (c.start y).2⟩⟩
  | cons e h ih =>
    intro y
    have eO : O h = O' h := funext fun z => propext (ih z).1
    have eU : U h = U' h := funext fun z => propext (ih z).2
    have join : ∀ {a b p q s t : Prop}, (a ↔ p) ∧ (b ↔ q) → (s ↔ p) ∧ (t ↔ q) → (a ↔ s) ∧ (b ↔ t) :=
      fun u v => ⟨u.1.trans v.1.symm, u.2.trans v.2.symm⟩
    cases e with
    | use x =>
      by_cases p : O h x ∧ U h x
      · exact join (c.use h x p.1 p.2 y) (d.use h x (eO ▸ p.1) (eU ▸ p.2) y)
      · exact join (c.other h x p y) (by rw [eO, eU]; exact d.other h x (by rw [← eO, ← eU]; exact p) y)
    | lend x w =>
      by_cases p : (∀ z, O h z ↔ z = x) ∧ w ≠ x
      · exact join (c.lend h x w p.1 p.2 y) (d.lend h x w (by rw [← eO]; exact p.1) p.2 y)
      · exact join (c.noLend h x w p y) (by rw [eO, eU]; exact d.noLend h x w (by rw [← eO]; exact p) y)
    | fetch x =>
      by_cases p : ∀ z, O h z ↔ z = x
      · exact join (c.fetch h x p y) (d.fetch h x (by rw [← eO]; exact p) y)
      · exact join (c.noFetch h x p y) (by rw [eO, eU]; exact d.noFetch h x (by rw [← eO]; exact p) y)
    | quit x =>
      by_cases p : O h x
      · have a := c.quit h x p y
        have b := d.quit h x (eO ▸ p) y
        exact ⟨⟨fun _ => b.1, fun _ => a.1⟩, ⟨fun _ => b.2, fun _ => a.2⟩⟩
      · by_cases q : U h x
        · exact join (c.back h x p q y) (by rw [eO]; exact d.back h x (by rw [← eO]; exact p) (eU ▸ q) y)
        · exact join (c.noQuit h x p q y) (by rw [eO, eU]; exact d.noQuit h x (by rw [← eO]; exact p) (by rw [← eU]; exact q) y)

omit [DecidableEq R] in
theorem sole (two : ∀ x : R, ∃ y, y ≠ x) (s : State R) (x : R) : (∀ z, ownS s z ↔ z = x) ↔ ∃ g, s = some (x, g) := by
  constructor
  · intro p
    match s with
    | none => obtain ⟨w, ne⟩ := two x; exact absurd ((p w).1 trivial) ne
    | some (o, g) => have e := (p o).1 rfl; subst e; exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩ z; exact Iff.rfl

theorem loan_meets (two : ∀ x : R, ∃ y, y ≠ x) : Conditions (own (R := R)) may where
  start _ := ⟨trivial, trivial⟩
  use h x p q y := by
    simp only [own, may, st] at *
    match e : st h with
    | none => simp [step, ownS, mayS]
    | some (o, none) => simp_all [step, ownS, mayS]
    | some (o, some g) => simp_all [step, ownS, mayS]
  other h x p y := by
    simp only [own, may, st] at *
    match e : st h with
    | none => simp_all [ownS, mayS]
    | some s => simp [step]
  lend h x y p ne z := by
    simp only [own, may, st] at *
    obtain ⟨g, e⟩ := (sole two _ x).1 p
    simp [e, step, ne, ownS, mayS]
  fetch h x p z := by
    simp only [own, may, st] at *
    obtain ⟨g, e⟩ := (sole two _ x).1 p
    simp [e, step, ownS, mayS]
  noLend h x y p z := by
    simp only [own, may, st] at *
    rw [sole two] at p
    match e : st h with
    | none => simp [step]
    | some (o, g) =>
      have n : ¬ (x = o ∧ y ≠ o) := fun ⟨a, b⟩ => p ⟨⟨g, by rw [e, a]⟩, a ▸ b⟩
      simp only [step, ite_eq_right n, iff_self, and_self]
  noFetch h x p z := by
    simp only [own, may, st] at *
    rw [sole two] at p
    match e : st h with
    | none => simp [step]
    | some (o, g) =>
      have n : ¬ x = o := fun a => p ⟨g, by rw [e, a]⟩
      simp only [step, ite_eq_right n, iff_self, and_self]
  quit h x p z := by
    simp only [own, may, st] at *
    match e : st h with
    | none => simp [step, ownS, mayS]
    | some (o, g) => rw [e] at p; simp only [ownS] at p; simp [step, p, ownS, mayS]
  back h x p q z := by
    simp only [own, may, st] at *
    match e : st h with
    | none => rw [e] at p; exact absurd trivial p
    | some (o, none) => rw [e] at p q; exact absurd q p
    | some (o, some g) =>
      rw [e] at p q; simp only [ownS, mayS] at p q; subst q
      simp [step, p, ownS, mayS]
  noQuit h x p q z := by
    simp only [own, may, st] at *
    match e : st h with
    | none => simp [step]
    | some (o, none) => rw [e] at p; simp only [ownS] at p; simp [step, p]
    | some (o, some g) =>
      rw [e] at p q; simp only [ownS, mayS] at p q
      have n : ¬ g = x := fun a => q a.symm
      simp [step, p, n]

/-- **A loan never moves title**: whatever is lent, used and called back, the owner stays the owner until it lets go. -/
theorem own_stays (o : R) (h : List (Ev R)) (p : ∃ g, st h = some (o, g)) : ∀ l : List (Ev R), Ev.quit o ∉ l → ∃ g, st (l ++ h) = some (o, g) := by
  intro l
  induction l with
  | nil => intro _; exact p
  | cons e l ih =>
    intro n
    obtain ⟨g, i⟩ := ih fun m => n (List.mem_cons_of_mem _ m)
    simp only [List.cons_append, st, i]
    cases e with
    | use z => exact ⟨g, rfl⟩
    | quit z =>
      have ne : z ≠ o := fun a => n (a ▸ List.mem_cons_self ..)
      by_cases q : g = some z
      · exact ⟨none, by simp [step, ne, q]⟩
      · exact ⟨g, by simp [step, ne, q]⟩
    | lend x y =>
      by_cases q : x = o ∧ y ≠ o
      · exact ⟨some y, by simp only [step, ite_eq_left q]⟩
      · exact ⟨g, by simp only [step, ite_eq_right q]⟩
    | fetch x =>
      by_cases q : x = o
      · exact ⟨none, by simp only [step, ite_eq_left q]⟩
      · exact ⟨g, by simp only [step, ite_eq_right q]⟩

/-- **Only the two of them can end a loan**: until the guest lets go, or the owner lets go, calls it back or lends it to another, the thing is the guest's to use, against everyone. -/
theorem guest_goes_on (o g : R) (h : List (Ev R)) (p : st h = some (o, some g)) : ∀ l : List (Ev R), Ev.quit g ∉ l → Ev.quit o ∉ l → Ev.fetch o ∉ l → (∀ y, Ev.lend o y ∉ l) →
    ∀ y, may (l ++ h) y ↔ y = g := by
  intro l a b c d
  have k : st (l ++ h) = some (o, some g) := by
    induction l with
    | nil => exact p
    | cons e l ih =>
      have i := ih (fun m => a (List.mem_cons_of_mem _ m)) (fun m => b (List.mem_cons_of_mem _ m)) (fun m => c (List.mem_cons_of_mem _ m))
        fun y m => d y (List.mem_cons_of_mem _ m)
      simp only [List.cons_append, st, i]
      cases e with
      | use z => rfl
      | quit z =>
        have n1 : z ≠ o := fun q => b (q ▸ List.mem_cons_self ..)
        have n2 : ¬ g = z := fun q => a (q ▸ List.mem_cons_self ..)
        simp [step, n1, n2]
      | lend x y =>
        have n : ¬ (x = o ∧ y ≠ o) := fun q => d y (q.1 ▸ List.mem_cons_self ..)
        simp only [step, ite_eq_right n]
      | fetch x =>
        have n : ¬ x = o := fun q => c (q ▸ List.mem_cons_self ..)
        simp only [step, ite_eq_right n]
  intro y
  simp only [may, k, mayS]

/-- The same history with every loan left out. -/
def strip : List (Ev R) → List (Ev R)
  | [] => []
  | .lend _ _ :: h => strip h
  | .fetch _ :: h => strip h
  | .use x :: h => .use x :: strip h
  | .quit x :: h => .quit x :: strip h

/-- Without loans no one but the owner may use a thing that has one. -/
theorem strip_st : ∀ h : List (Ev R), st (strip h) = (st h).map fun s => (s.1, none) := by
  intro h
  induction h with
  | nil => rfl
  | cons e h ih =>
    cases e with
    | use x => simp only [strip, st, ih]; match st h with
      | none => rfl
      | some s => rfl
    | quit x => simp only [strip, st, ih]; match st h with
      | none => rfl
      | some (o, g) =>
        by_cases a : x = o
        · simp [step, a]
        · by_cases b : g = some x <;> simp [step, a, b]
    | lend x y => simp only [strip, st, ih]; match st h with
      | none => rfl
      | some (o, g) => simp only [step, Option.map_some]; split <;> rfl
    | fetch x => simp only [strip, st, ih]; match st h with
      | none => rfl
      | some (o, g) => simp only [step, Option.map_some]; split <;> rfl

/-- **A loan costs no one but the lender.** Leave every loan out of the history: the owner is the same, and whoever could use the thing then can use it with the loans too, the owner
excepted, which can call the thing back. -/
theorem loan_costs_lender_only (h : List (Ev R)) (y : R) : (own (strip h) y ↔ own h y) ∧
    (may (strip h) y → may h y ∨ ∃ g, st h = some (y, some g) ∧ may (.fetch y :: h) y) := by
  simp only [own, may, strip_st, st]
  match e : st h with
  | none => exact ⟨Iff.rfl, fun _ => Or.inl trivial⟩
  | some (o, none) => exact ⟨Iff.rfl, fun p => Or.inl p⟩
  | some (o, some g) =>
    refine ⟨Iff.rfl, fun p => Or.inr ⟨g, ?_, ?_⟩⟩
    · have q : y = o := p
      rw [q]
    · have q : y = o := p
      simp [step, q, mayS]

end AE.Loan

/-! ## Acts with an end of their own (#83; R17, R24)

The derivation of R24 (#79) reads a run of one robot's use as one act. Here each round of use says whether it finishes the act it belongs to (`use x true`), which is something other than
letting the thing go (`quit x`). That splits what the derivation asks for into parts.

* A timer fails even for short acts: one of two rounds, begun as the time runs out, is cut off (`late_start`).
* Turns that come round finish everyone's acts if an act may be broken off and resumed (`resumed`). If it may not, turns of `n` rounds finish exactly the acts that fit (`turn_fits`).
* Let every act, once permitted, be finished unbroken. That still doesn't give title: a thing that is its user's until the act is over and then open to all (`law false`) does as well as
  title (`law true`), for acts of every length (`base_both`, `finish`), and they part at the first act that ends (`part_ways`).
* What parts them is whether the end of an act changes what is permitted. If it doesn't, title is the only rule (`blind_title`); if it opens the thing, use by the act is
  (`per_act_unique`). Where no act is over until its user lets go, the two are the same (`agree_undone`).
So R17 excludes timers, and something else has to exclude tenure by the act. It isn't R23 (#84). -/

namespace AE.Endpoint

variable {R : Type}

/-- After `n` rounds of its own use the finder is still permitted to begin; after one round more anyone may take the thing. -/
theorem late_start [DecidableEq R] (n : Nat) (x y : R) (ne : y ≠ x) :
    AE.Settled.term n (List.replicate n (some x)) x ∧ AE.Settled.term n (some x :: List.replicate n (some x)) y := by
  have t := AE.Settled.term_ends n x y ne
  exact ⟨t.1, t.2.1⟩

/-- Of the `k` rounds from `t`, how many are `x`'s. -/
def rounds [DecidableEq R] (σ : Nat → R) (x : R) (t : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => rounds σ x t k + if σ (t + k) = x then 1 else 0

theorem rounds_mono [DecidableEq R] (σ : Nat → R) (x : R) (t a : Nat) : ∀ b, rounds σ x t a ≤ rounds σ x t (a + b) := by
  intro b
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- **If an act may be resumed, any turns that keep coming round finish it**, whoever's it is and however long. -/
theorem resumed [DecidableEq R] (σ : Nat → R) (x : R) (again : ∀ t, ∃ s, t ≤ s ∧ σ s = x) (t : Nat) : ∀ len, ∃ k, len ≤ rounds σ x t k := by
  intro len
  induction len with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ len ih =>
    obtain ⟨k, p⟩ := ih
    obtain ⟨s, le, e⟩ := again (t + k)
    obtain ⟨b, rfl⟩ : ∃ b, s = t + (k + b) := ⟨s - (t + k), by omega⟩
    refine ⟨k + b + 1, ?_⟩
    have m := rounds_mono σ x t k b
    simp only [rounds, e, ite_true]
    omega

/-- Turns of `n` rounds among `N` robots. -/
def turn (n N t : Nat) : Nat := t / n % N

/-- **Unbroken, turns finish exactly the acts that fit in one.** -/
theorem turn_fits (n N x len t : Nat) (hn : 0 < n) (hN : 2 ≤ N) (hx : x < N) : (∃ s, t ≤ s ∧ ∀ i, i < len → turn n N (s + i) = x) ↔ len ≤ n := by
  constructor
  · rintro ⟨s, _, a⟩
    refine Nat.le_of_not_lt fun lt => ?_
    have p := a 0 (by omega)
    have q := a n lt
    simp only [turn, Nat.add_zero, Nat.add_div_right s hn] at p q
    rw [Nat.add_mod, p, Nat.mod_eq_of_lt (show 1 < N by omega)] at q
    by_cases c : x + 1 < N
    · rw [Nat.mod_eq_of_lt c] at q; omega
    · have e : x + 1 = N := by omega
      rw [e, Nat.mod_self] at q; omega
  · intro le
    refine ⟨n * (N * t + x), ?_, fun i lt => ?_⟩
    · have a : t ≤ N * t := Nat.le_mul_of_pos_left t (by omega)
      have b : N * t + x ≤ n * (N * t + x) := Nat.le_mul_of_pos_left _ hn
      omega
    · rw [turn, Nat.mul_add_div hn, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le lt le), Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

/-- `use x true` is a round of use that finishes the act it belongs to. -/
inductive Ev (R : Type) where
  | use (x : R) (last : Bool)
  | quit (x : R)

abbrev Law (R : Type) := List (Ev R) → R → Prop

/-- What is asked whatever the end of an act does. -/
structure Base (L : Law R) : Prop where
  start : ∀ y, L [] y
  /- R17, R19: an act begun by permission may go on, alone, while it isn't finished -/
  unfinished : ∀ h x, L h x → ∀ y, L (.use x false :: h) y ↔ y = x
  /- R21 -/
  settled : ∀ h x b, ¬ L h x → ∀ y, L (.use x b :: h) y ↔ L h y
  /- R5 -/
  quit : ∀ h x, L h x → ∀ y, L (.quit x :: h) y
  noQuit : ∀ h x, ¬ L h x → ∀ y, L (.quit x :: h) y ↔ L h y

/-- **Then every act may be finished**, however long. -/
theorem finish (L : Law R) (b : Base L) (h : List (Ev R)) (x : R) (p : L h x) : ∀ len y, L (List.replicate (len + 1) (.use x false) ++ h) y ↔ y = x := by
  intro len
  induction len with
  | zero => exact b.unfinished h x p
  | succ len ih =>
    intro y
    rw [List.replicate_succ, List.cons_append]
    exact b.unfinished _ x ((ih x).2 rfl) y

/-- Title (`keep = true`), or tenure by the act (`keep = false`): the thing is open again once the act is over. -/
def law (keep : Bool) : Law R
  | [], _ => True
  | .use x last :: h, y => (law keep h x ∧ (y = x ∨ (last = true ∧ keep = false))) ∨ (¬ law keep h x ∧ law keep h y)
  | .quit x :: h, y => law keep h x ∨ law keep h y

theorem base_both (keep : Bool) : Base (law (R := R) keep) where
  start _ := trivial
  unfinished h x p y := by simp [law, p]
  settled h x b p y := by simp [law, p]
  quit h x p y := Or.inl p
  noQuit h x p y := by simp [law, p]

/-- **They part at the first act that ends.** -/
theorem part_ways (x y : R) (ne : y ≠ x) : ¬ law true [.use x true] y ∧ law false [.use x true] y := by
  simp [law, ne]

/-- A rule is fixed by what the end of an act does. -/
theorem by_end (L : Law R) (keep : Bool) (b : Base L) (e : ∀ h x, L h x → ∀ y, L (.use x true :: h) y ↔ (y = x ∨ keep = false)) : ∀ h y, L h y ↔ law keep h y := by
  intro h
  induction h with
  | nil => intro y; exact ⟨fun _ => trivial, fun _ => b.start y⟩
  | cons g h ih =>
    intro y
    cases g with
    | use x last =>
      by_cases p : L h x
      · have q := (ih x).1 p
        cases last with
        | false => rw [b.unfinished h x p y, (base_both keep).unfinished h x q y]
        | true => rw [e h x p y]; simp [law, q]
      · rw [b.settled h x last p y, (base_both keep).settled h x last (fun q => p ((ih x).2 q)) y]; exact ih y
    | quit x =>
      by_cases p : L h x
      · exact ⟨fun _ => Or.inl ((ih x).1 p), fun _ => b.quit h x p y⟩
      · rw [b.noQuit h x p y, (base_both keep).noQuit h x (fun q => p ((ih x).2 q)) y]; exact ih y

/-- **If the end of an act changes nothing that is permitted, title is the only rule.** -/
theorem blind_title (L : Law R) (b : Base L) (blind : ∀ h x y, L (.use x true :: h) y ↔ L (.use x false :: h) y) : ∀ h y, L h y ↔ law true h y :=
  by_end L true b fun h x p y => by rw [blind h x y, b.unfinished h x p y]; simp

/-- If it opens the thing, tenure by the act is. -/
theorem per_act_unique (L : Law R) (b : Base L) (opened : ∀ h x, L h x → ∀ y, L (.use x true :: h) y) : ∀ h y, L h y ↔ law false h y :=
  by_end L false b fun h x p y => ⟨fun _ => Or.inr rfl, fun _ => opened h x p y⟩

/-- **The leave it gives others doesn't hold up**: once the user takes up a new act with the thing, it is gone (as in #70). -/
theorem leave_gone (h : List (Ev R)) (x y : R) (ne : y ≠ x) (p : law false h x) : ¬ law false (.use x false :: h) y :=
  fun q => ne (((base_both false).unfinished h x p y).1 q)

/-- **Where no act is over until its user lets go, the two rules are one.** -/
theorem agree_undone : ∀ h : List (Ev R), (∀ x, Ev.use x true ∉ h) → ∀ y, law true h y ↔ law false h y := by
  intro h
  induction h with
  | nil => intro _ _; exact Iff.rfl
  | cons g h ih =>
    intro n y
    have i := ih fun x m => n x (List.mem_cons_of_mem _ m)
    cases g with
    | use x last =>
      cases last with
      | true => exact absurd (List.mem_cons_self ..) (n x)
      | false => simp only [law, i x, i y]; simp
    | quit x => simp only [law, i x, i y]

end AE.Endpoint

/-! ## What R23 does and doesn't exclude (#84; R23, R25)

#83 said that R23 excludes tenure by the act, a thing being its user's until the act is over. It doesn't. The rule can treat arguing like eating or sleeping, so that who is arguing makes
no difference (`per_act_blind`). The weaker form of R23, that a permission holds up when contested, doesn't settle it either. Asked of every permission it is too strong: no rule here
meets it, title included, since whoever takes up an open thing ends the leave the others had (`contest_too_strong`). Asked of the one that held the thing, it gives title
(`holder_contests`), but that takes for granted that a robot still counts as the holder once its act is over, which is the point in dispute.

What does decide is whether others can tell that an act is over. If they can't, then two histories look alike to them and tenure by the act permits in one what it forbids in the other
(`cant_tell`). If what is permitted may depend only on what others can tell (R25), title is the only rule (`unseen_title`). But where the end of an act is plain to see, tenure by the
act passes that too (`seen_end_passes`). -/

namespace AE.Endpoint

variable {R : Type}

/-- A round of use, whether it finishes the act, and whether the act is one of arguing. -/
inductive Kind (R : Type) where
  | use (x : R) (last arguing : Bool)
  | quit (x : R)

def Kind.ev : Kind R → Ev R
  | .use x last _ => .use x last
  | .quit x => .quit x

/-- The same round, whatever it was used for. -/
def Kind.as (arguing : Bool) : Kind R → Kind R
  | .use x last _ => .use x last arguing
  | .quit x => .quit x

/-- **Tenure by the act doesn't depend on who is arguing**, and gives no lasting title. So R23 doesn't exclude it. -/
theorem per_act_blind (x y : R) (ne : y ≠ x) :
    (∀ (a : Bool) (h : List (Kind R)) z, law false ((h.map (Kind.as a)).map Kind.ev) z ↔ law false (h.map Kind.ev) z) ∧
      ∀ a, law false ([Kind.use x true a].map Kind.ev) y ∧ ¬ law true ([Kind.use x true a].map Kind.ev) y := by
  refine ⟨fun a h z => ?_, fun a => ⟨(part_ways x y ne).2, (part_ways x y ne).1⟩⟩
  have e : (h.map (Kind.as a)).map Kind.ev = h.map Kind.ev := by
    rw [List.map_map]
    refine List.map_congr_left fun k _ => ?_
    cases k <;> rfl
  rw [e]

/-- **Asked of every permission, holding up when contested is too much**: no rule that lets an act begun by permission go on alone meets it. -/
theorem contest_too_strong (L : Law R) (b : Base L) (x y : R) (ne : y ≠ x) : ¬ ∀ h, L h y → L (.use x false :: h) y :=
  fun c => ne ((b.unfinished [] x (b.start x) y).1 (c [] (b.start y)))

/-- **Asked of the one that held the thing, it is title**: what others may do once its act is over they might have done while it went on, and it may itself go on. -/
theorem holder_contests (L : Law R) (b : Base L) : (∀ h y, L h y ↔ law true h y) ↔
    (∀ h x y, L h x → L (.use x true :: h) y → L (.use x false :: h) y) ∧ ∀ h x, L h x → L (.use x true :: h) x := by
  constructor
  · intro e
    refine ⟨fun h x y p q => ?_, fun h x p => ?_⟩
    · have p' := (e h x).1 p
      have q' := (e _ y).1 q
      simp only [law, p', true_and, not_true, false_and, or_false] at q'
      simp at q'
      exact (b.unfinished h x p y).2 q'
    · exact (e _ x).2 (Or.inl ⟨(e h x).1 p, Or.inl rfl⟩)
  · rintro ⟨c, k⟩
    refine by_end L true b fun h x p y => ⟨fun q => Or.inl ((b.unfinished h x p y).1 (c h x y p q)), fun q => ?_⟩
    rcases q with rfl | q
    · exact k h y p
    · cases q

/-- What others see of a round when they can't tell whether the act is over. -/
def look : Ev R → Ev R
  | .use x _ => .use x false
  | .quit x => .quit x

/-- **If what is permitted depends only on what others can tell, and they can't tell that an act is over, title is the only rule.** -/
theorem unseen_title (L : Law R) (b : Base L) (seen : ∀ h h', h.map look = h'.map look → ∀ y, L h y ↔ L h' y) : ∀ h y, L h y ↔ law true h y :=
  blind_title L b fun h x => seen (.use x true :: h) (.use x false :: h) rfl

/-- And title does depend only on that. -/
theorem title_seen : ∀ (h : List (Ev R)) (y : R), law true h y ↔ law true (h.map look) y := by
  intro h
  induction h with
  | nil => intro _; exact Iff.rfl
  | cons g h ih =>
    intro y
    cases g with
    | use x last => simp only [List.map_cons, look, law, ← ih x, ← ih y]; simp
    | quit x => simp only [List.map_cons, look, law, ← ih x, ← ih y]

/-- **Tenure by the act can't then be followed**: two histories look alike, and it lets another take the thing in one and forbids it in the other. -/
theorem cant_tell (x y : R) (ne : y ≠ x) : ∃ h h' : List (Ev R), h.map look = h'.map look ∧ law false h y ∧ ¬ law false h' y :=
  ⟨[.use x true], [.use x false], rfl, (part_ways x y ne).2, by simp [law, ne]⟩

/-- A round of use, whether it finishes the act, and whether anyone can see that it does. -/
inductive Shown (R : Type) where
  | use (x : R) (last plain : Bool)
  | quit (x : R)

/-- What is plain to all: an end only where it shows. -/
def Shown.ev : Shown R → Ev R
  | .use x last plain => .use x (last && plain)
  | .quit x => .quit x

/-- **Where an end is plain to see, tenure by the act passes that as well.** Let a thing be open once its user's act is plainly over. The rule depends only on what all can see, an act that
isn't over may go on, and there is no lasting title. -/
theorem seen_end_passes (x y : R) (ne : y ≠ x) : let L : List (Shown R) → R → Prop := fun h => law false (h.map Shown.ev)
    (∀ h h', h.map Shown.ev = h'.map Shown.ev → ∀ z, L h z ↔ L h' z) ∧
      (∀ h w, L h w → ∀ plain z, L (.use w false plain :: h) z ↔ z = w) ∧
      L [.use x true true] y ∧ ¬ L [.use x true false] y := by
  refine ⟨fun h h' e z => ?_, fun h w p plain z => ?_, (part_ways x y ne).2, ?_⟩
  · show law false _ z ↔ law false _ z
    rw [e]
  · exact (base_both false).unfinished _ w p z
  · show ¬ law false [.use x false] y
    simp [law, ne]

end AE.Endpoint

/-! ## Why title outlasts a use that is plainly over (#85; open question 021)

#84 left one rival standing: a thing is open once its user's act is plainly over. Two grounds reach further.

*An open claim keeps its means.* A claim stays open to criticism until it is withdrawn, and its proposer answers with the means it argued from (R13, both parts). Then the end of an act of
arguing doesn't end what the act was permitted, and if the rule treats a use nobody argues from as it treats one argued from (R23), the same goes for every act: title is the only rule
(`open_claims_title`). Without R23 a rule may end the eater's tenure and not the speaker's (`without_blind`); without R13's second part, everyone's (`per_act_blind`, #84).

*A mark.* Let a user that wants to keep a thing say so by a mark anyone can see, a fence or a note, and let a use that ends unmarked open the thing. That rule is title, with an unmarked end
read as dropping the thing (`marks_are_title`). So the rival and title differ only in what counts as letting go (C7). -/

namespace AE.Endpoint

variable {R : Type}

/-- Each round as it would be had nobody been arguing. -/
def Kind.lift : Ev R → Kind R
  | .use x last => .use x last false
  | .quit x => .quit x

theorem ev_lift (h : List (Ev R)) : (h.map Kind.lift).map Kind.ev = h := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id h]
  exact List.map_congr_left fun e _ => by cases e <;> rfl

/-- **An open claim keeps its means: then title is the only rule.** The rule doesn't depend on who argues (it reads rounds without their kind: R23), and the end of an act of arguing
leaves standing what it was permitted (R13). -/
theorem open_claims_title (L : Law R) (b : Base L) (keeps : ∀ (h : List (Kind R)) x y, L ((Kind.use x true true :: h).map Kind.ev) y ↔ L ((Kind.use x false true :: h).map Kind.ev) y) :
    ∀ h y, L h y ↔ law true h y :=
  blind_title L b fun h x y => by
    have k := keeps (h.map Kind.lift) x y
    simp only [List.map_cons, Kind.ev, ev_lift] at k
    exact k

/-- **Without R23** a rule may keep the speaker's claim and end the eater's: it opens a thing at the end of an act only if nobody argued from it. -/
def eaterEnds : Kind R → Ev R
  | .use x last arguing => .use x (last && !arguing)
  | .quit x => .quit x

theorem without_blind (x y : R) (ne : y ≠ x) :
    (∀ (h : List (Kind R)) w z, law false ((Kind.use w true true :: h).map eaterEnds) z ↔ law false ((Kind.use w false true :: h).map eaterEnds) z) ∧
      law false ([Kind.use x true false].map eaterEnds) y ∧ ¬ law false ([Kind.use x true true].map eaterEnds) y := by
  refine ⟨fun h w z => by simp [eaterEnds], (part_ways x y ne).2, ?_⟩
  simp [eaterEnds, law, ne]

/-- A round of use, whether it ends the act, and whether its user marked the thing as still wanted. -/
inductive Marked (R : Type) where
  | use (x : R) (last kept : Bool)
  | quit (x : R)

/-- The rival with marks: open once an act ends unmarked. -/
def Marked.ev : Marked R → Ev R
  | .use x last kept => .use x (last && !kept)
  | .quit x => .quit x

/-- The same history read under title, an unmarked end being the user's dropping the thing. -/
def Marked.drops : Marked R → List (Ev R)
  | .use x last kept => if last && !kept then [.quit x, .use x false] else [.use x false]
  | .quit x => [.quit x]

/-- **With marks the rival is title**, an end left unmarked being read as letting go. -/
theorem marks_are_title : ∀ (h : List (Marked R)) y, law false (h.map Marked.ev) y ↔ law true (h.flatMap Marked.drops) y := by
  intro h
  induction h with
  | nil => intro _; exact Iff.rfl
  | cons e h ih =>
    intro y
    cases e with
    | use x last kept =>
      cases last <;> cases kept <;> simp only [List.map_cons, List.flatMap_cons, Marked.ev, Marked.drops, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false,
        List.cons_append, List.nil_append, ite_true, ite_false, Bool.false_eq_true, law, ih x, ih y] <;> by_cases p : law true (h.flatMap Marked.drops) x <;> simp [p]
    | quit x => simp only [List.map_cons, List.flatMap_cons, Marked.ev, Marked.drops, List.cons_append, List.nil_append, law, ih x, ih y]

end AE.Endpoint

/-! ## A ground for R13(b): answering belongs to the claim (#86)

#85 put the dispute over lasting title on R13(b): a proposer answers with the means it argued from. Read a claim as dialogue logic does, as an undertaking to defend it when it is
attacked. Then answering a criticism is part of the act of claiming, and while the claim stands the act isn't over; a speech that ends is a pause in it. Counted so, R17 (an act once
begun is finished unbroken, with the thing it began with) already gives R13(b), and with R23 title is the only rule (`answers_belong`). The critic who says "answer from elsewhere" counts the
answer as an act of its own, and then each speech is a whole act and the rival stands (`per_act_blind`). So R13(b) is no premise of its own: it is R17's way of counting acts, applied to
claims and their defence. -/

namespace AE.Endpoint

variable {R : Type}

/-- How a round counts under the dialogical reading: the end of a speech isn't the end of the act of claiming, since its defence is still owed. -/
def Kind.act : Kind R → Ev R
  | .use x _ true => .use x false
  | .use x last false => .use x last
  | .quit x => .quit x

/-- **If answering belongs to the claim, title is the only rule.** A rule meets the base conditions for acts counted so (R17), and doesn't depend on who is arguing (R23): both say what it
permits after the same rounds. -/
theorem answers_belong (L : Law R) (b : Base L) (same : ∀ h : List (Kind R), ∀ y, L (h.map Kind.ev) y ↔ L (h.map Kind.act) y) : ∀ h y, L h y ↔ law true h y := by
  refine open_claims_title L b fun h x y => ?_
  have e1 := same (Kind.use x true true :: h) y
  have e2 := same (Kind.use x false true :: h) y
  simp only [List.map_cons, Kind.act] at e1 e2
  exact e1.trans e2.symm

/-- The rival counts each speech as a whole act: then nothing ties the rounds together, and the two readings part. -/
theorem answer_apart (x y : R) (ne : y ≠ x) : law false ([Kind.use x true true].map Kind.ev) y ∧ ¬ law false ([Kind.use x true true].map Kind.act) y := by
  refine ⟨(part_ways x y ne).2, ?_⟩
  simp [Kind.act, law, ne]

end AE.Endpoint

/-! ## Rights in a path, one by one (#87; open question 019)

Hoppe's keeper of a street does several things at once: it looks after it, refuses strangers, and could close it. Schlager and Ostrom tell such rights apart (access, management,
exclusion, alienation), and Hohfeld tells a liberty from a claim. Here they are separate uses of one path, and the rule of #80 is applied to them.
* Looking after a path bars only a second keeper and closing, so strangers may still walk it (`manage_admits`).
* Refusing newcomers bars their walking, but not the walking of those who came first (`guard_excludes`).
* Neither, alone or together, lets the path be closed on someone who walked it before (`walker_claim`). The walker's right has two parts: a liberty to walk, shared with all,
  and a claim that it not be closed, which binds even the keeper.
So the incidents come apart, and Hoppe's street is the case where one robot holds management and exclusion together. -/

namespace AE.Scope

variable {R : Type}

/-- Walking it, looking after it, refusing newcomers, closing it. -/
inductive Inc where
  | pass | manage | guard | close

def inc : Inc → Inc → Prop
  | .pass, .close => True
  | .pass, _ => False
  | .manage, .manage => True
  | .manage, .close => True
  | .manage, _ => False
  | .guard, .pass => True
  | .guard, .guard => True
  | .guard, .close => True
  | .guard, _ => False
  | .close, _ => True

/-- **Looking after a path keeps no one off it.** -/
theorem manage_admits (x o z : R) (ox : o ≠ x) : may inc [.use o .manage, .use x .pass] o .manage ∧ may inc [.use o .manage, .use x .pass] z .pass := by
  refine ⟨Or.inl (Or.inr ⟨rfl, rfl, Or.inr fun w u s b => ?_⟩), Or.inr fun w u s b => ?_⟩
  · rcases s with s | ⟨rfl, rfl, _⟩
    · exact s.elim
    · exact b.elim
  · rcases s with (s | ⟨rfl, rfl, _⟩) | ⟨rfl, rfl, _⟩
    · exact s.elim
    · exact b.elim
    · exact b.elim

/-- **Refusing newcomers bars them, and not those who came first.** -/
theorem guard_excludes (x o z : R) (zx : z ≠ x) (zo : z ≠ o) :
    may inc [.use o .guard, .use x .pass] x .pass ∧ ¬ may inc [.use o .guard, .use x .pass] z .pass := by
  have a : S inc [Ev.use x .pass] x .pass := Or.inr ⟨rfl, rfl, Or.inr fun _ _ s _ => s.elim⟩
  have g : S inc [.use o .guard, .use x .pass] o .guard := by
    refine Or.inr ⟨rfl, rfl, Or.inr fun w u s b => ?_⟩
    rcases s with s | ⟨rfl, rfl, _⟩
    · exact s.elim
    · exact b.elim
  refine ⟨Or.inl (Or.inl a), ?_⟩
  rintro (p | p)
  · rcases p with (p | ⟨q, _, _⟩) | ⟨_, q, _⟩
    · exact p
    · exact zx q
    · cases q
  · exact zo (p o .guard g trivial).symm

/-- While one robot may walk the path, no other has closed it. -/
theorem walker_apart : ∀ h (x y : R), S inc h x .pass → S inc h y .close → y = x := by
  intro h
  induction h with
  | nil => intro x y p; exact p.elim
  | cons e h ih =>
    intro x y p q
    cases e with
    | leave z w => exact ih x y p.1 q.1
    | use z w =>
      rcases p with p | ⟨rfl, e1, o⟩
      · rcases q with q | ⟨rfl, e2, o⟩
        · exact ih x y p q
        · rcases o with o | o
          · exact ih x y p (by rw [e2]; exact o)
          · exact (o x .pass p (by rw [← e2]; trivial)).symm
      · rcases q with q | ⟨rfl, e2, _⟩
        · rcases o with o | o
          · exact ih x y (by rw [e1]; exact o) q
          · exact o y .close q trivial
        · rfl

/-- **The walker's claim binds the keeper too**: whoever looks after the path or refuses newcomers, it may not close it on one that walked it and hasn't let it go. -/
theorem walker_claim (h : List (Ev R Inc)) (x y : R) (ne : y ≠ x) (s : S inc h x .pass) (l : List (Ev R Inc)) (n : Ev.leave x .pass ∉ l) :
    may inc (l ++ h) x .pass ∧ ¬ may inc (l ++ h) y .close := by
  have k := goes_on inc h x .pass s l n
  refine ⟨k.2, ?_⟩
  rintro (p | p)
  · exact ne (walker_apart (l ++ h) x y k.1 p)
  · exact ne (p x .pass k.1 trivial).symm

end AE.Scope

/-! ## Co-owners (#88; #28)

#28 refutes joint ownership by agreement in the sense of a right to use or take what one's partner holds. Kinsella and Hoppe (KC5, HC5) mean something else: a thing held by
several against the world, used among them by some arrangement. With deciding told apart from using (#82), that is consistent. Here a sole owner may admit a partner; any owner may use
the thing while no one is using it; a robot that stops using keeps its share; and one that gives up its share leaves the rest to the others, or the thing open if it was the last.
* Against the world it is title: no one else may use the thing while it has an owner (`stranger_barred`).
* Between partners, a use is secure: while one uses it, the other may not (`partner_barred`), which is what #28 shows.
* A share lasts until its holder gives it up, whatever else happens (`share_lasts`), and the last one to give up its share leaves the thing open (`last_opens`).
* Without admissions there is at most one owner, and this is title (`one_owner`).
So #28 stands for what it says, and joint title is something else, which passes. -/

namespace AE.Joint

variable {R : Type} [DecidableEq R]

structure St (R : Type) where
  owners : List R
  user : Option R

inductive Ev (R : Type) where
  | use (x : R)
  | stop (x : R)
  | quit (x : R)
  | admit (x y : R)

def step : Ev R → St R → St R
  | .use z, s => if s.owners = [] then ⟨[z], some z⟩ else if s.user = none ∧ z ∈ s.owners then ⟨s.owners, some z⟩ else s
  | .stop z, s => if s.user = some z then ⟨s.owners, none⟩ else s
  | .quit z, s => ⟨s.owners.erase z, if s.user = some z then none else s.user⟩
  | .admit x y, s => if s.owners = [x] ∧ y ≠ x then ⟨[x, y], s.user⟩ else s

def st : List (Ev R) → St R
  | [] => ⟨[], none⟩
  | e :: h => step e (st h)

/-- Who may use the thing now: anyone, if it has no owner; otherwise an owner, while no one else uses it. -/
def may (h : List (Ev R)) (y : R) : Prop := (st h).owners = [] ∨ (y ∈ (st h).owners ∧ ((st h).user = none ∨ (st h).user = some y))

/-- **Against the world it is title.** -/
theorem stranger_barred (h : List (Ev R)) (y : R) (o : (st h).owners ≠ []) (n : y ∉ (st h).owners) : ¬ may h y := by
  rintro (p | ⟨m, _⟩)
  · exact o p
  · exact n m

/-- **Between partners, a use is secure**: while one uses the thing, the other may not. -/
theorem partner_barred (h : List (Ev R)) (x y : R) (ne : y ≠ x) (u : (st h).user = some x) (o : (st h).owners ≠ []) : ¬ may h y := by
  rintro (p | ⟨_, q | q⟩)
  · exact o p
  · rw [u] at q; cases q
  · rw [u] at q; exact ne (Option.some.inj q).symm

/-- Whoever may take the thing up, and does, is then its user. -/
theorem takes (h : List (Ev R)) (x : R) (p : may h x) : (st (.use x :: h)).user = some x := by
  simp only [st, step]
  rcases p with p | ⟨m, q | q⟩
  · simp [p]
  · by_cases e : (st h).owners = []
    · simp [e]
    · simp [e, q, m]
  · by_cases e : (st h).owners = []
    · simp [e]
    · by_cases n : (st h).user = none
      · simp [e, n, m]
      · simp [e, q]

/-- **A share lasts until its holder gives it up.** -/
theorem share_lasts (x : R) (h : List (Ev R)) (m : x ∈ (st h).owners) : ∀ l : List (Ev R), Ev.quit x ∉ l → x ∈ (st (l ++ h)).owners := by
  intro l
  induction l with
  | nil => intro _; exact m
  | cons e l ih =>
    intro n
    have i := ih fun k => n (List.mem_cons_of_mem _ k)
    have ne : (st (l ++ h)).owners ≠ [] := fun e => by rw [e] at i; cases i
    simp only [List.cons_append, st]
    cases e with
    | use z => simp only [step, ne, ite_false]; split <;> assumption
    | stop z => simp only [step]; split <;> assumption
    | quit z =>
      have zx : z ≠ x := fun e => n (e ▸ List.mem_cons_self ..)
      exact (List.mem_erase_of_ne (Ne.symm zx)).2 i
    | admit a b =>
      simp only [step]
      split
      · next c => rw [c.1] at i; simp at i; simp [i]
      · exact i

/-- **The last to give up its share leaves the thing open.** -/
theorem last_opens (h : List (Ev R)) (x : R) (o : (st h).owners = [x]) (y : R) : may (.quit x :: h) y := by
  left; simp [st, step, o]

/-- Without admissions there is never more than one owner: title. -/
theorem one_owner : ∀ h : List (Ev R), (∀ x y, Ev.admit x y ∉ h) → (st h).owners.length ≤ 1 := by
  intro h
  induction h with
  | nil => intro _; simp [st]
  | cons e h ih =>
    intro n
    have i := ih fun x y m => n x y (List.mem_cons_of_mem _ m)
    simp only [st]
    cases e with
    | use z => simp only [step]; split
               · simp
               · split <;> exact i
    | stop z => simp only [step]; split <;> exact i
    | quit z => exact Nat.le_trans (List.length_erase_le ..) i
    | admit a b => exact absurd (List.mem_cons_self ..) (n a b)

/-- And with one, two may own a thing together, each keeping the other off while it uses it. -/
theorem two_owners (x y : R) (ne : y ≠ x) : (st [.admit x y, .use x]).owners = [x, y] ∧ may [.stop x, .admit x y, .use x] y ∧ ¬ may [.use x, .admit x y, .use x] y := by
  have a : (st [Ev.admit x y, .use x]).owners = [x, y] := by simp [st, step, ne]
  refine ⟨a, Or.inr ⟨by simp [st, step, ne], Or.inl (by simp [st, step, ne])⟩, partner_barred _ x y ne (by simp [st, step, ne]) (by simp [st, step, ne])⟩

end AE.Joint

/-! ## Notice that is false or disputed (#89; #74, R25)

#74 found that a rule may wait for notice before force, and that a plea only the holder can check won't do. Here the question is the other way round: when may force recover a thing
at all, if what is permitted may turn only on what others can tell (R25)? `wrong h` says that, after the events `h`, the holder holds what isn't its; `F h` says force against it is
permitted. A rule *recovers* if force is permitted against every wrong, and is *safe* if never against a holder in the right.
* Such a rule exists, depending only on what is seen, exactly when the wrong itself can be told from what is seen (`just_and_seen_iff`).
* Where it can't, every rule fails one side: two histories look alike, one with a taker and one with a rightful holder, and the rule must treat them alike (`disputed`).
* A notice that is only words, given alike whether it is true or false, tells nothing (`words_alone`).
So notice settles a dispute only as evidence. Where the record doesn't show who is in the right, no rule both recovers and is safe, and the choice is between force at the risk of the
innocent and no force until something is shown: a hearing is that. -/

namespace AE.Notice

variable {H O : Type}

/-- **Recovery without risk to the innocent, under R25, exactly when the wrong can be seen.** -/
theorem just_and_seen_iff (look : H → O) (wrong : H → Prop) :
    (∃ F : H → Prop, (∀ h h', look h = look h' → (F h ↔ F h')) ∧ (∀ h, wrong h → F h) ∧ ∀ h, ¬ wrong h → ¬ F h) ↔
      ∀ h h', look h = look h' → (wrong h ↔ wrong h') := by
  constructor
  · rintro ⟨F, seen, rec, safe⟩ h h' e
    have k : ∀ h, F h ↔ wrong h := fun h => ⟨fun f => Classical.byContradiction fun n => safe h n f, rec h⟩
    rw [← k h, ← k h']
    exact seen h h' e
  · intro s
    exact ⟨wrong, s, fun _ w => w, fun _ n => n⟩

/-- **Where it can't be seen, every rule fails one side.** -/
theorem disputed (look : H → O) (wrong : H → Prop) (F : H → Prop) (seen : ∀ h h', look h = look h' → (F h ↔ F h')) (h h' : H) (e : look h = look h')
    (taken : wrong h) (rightful : ¬ wrong h') : ¬ ((wrong h → F h) ∧ (¬ wrong h' → ¬ F h')) :=
  fun ⟨rec, safe⟩ => safe rightful ((seen h h' e).1 (rec taken))

/-- **Words alone tell nothing**: a notice given alike in both histories leaves them alike. -/
theorem words_alone {N : Type} (look : H → O) (said : H → N) (h h' : H) (e : look h = look h') (same : said h = said h') :
    (look h, said h) = (look h', said h') := by
  rw [e, same]

end AE.Notice

/-! ## When the evidence is the thing (#90; #86)

#86 rests R13(b) on counting a claim's defence as part of the act of claiming. An independent ground for that is wanted. A general one fails: where a room is open to all and
each robot gets it in turn for as long as it needs (#62, `forum_secure`), any defence that needs no particular thing can be given there, so "answer elsewhere" is always possible.
What is left is the case where the defence needs the very thing: a proof written on this board, an object shown, a field whose crop is the evidence. There tenure by the act
lets the defence be lost. Once the act is over another robot may take the thing up, and from then on its first user may not touch it until the taker lets go (`evidence_lost`).
So the defence is at the taker's leave, against R18's chance at no one's leave. Under title it may always be given (`evidence_kept`). -/

namespace AE.Endpoint

variable {R : Type}

/-- **Under tenure by the act the evidence can be lost**: after `x`'s act, `y` takes the thing up, and `x` may not use it again however long `y` goes on. -/
theorem evidence_lost (x y : R) (ne : y ≠ x) : ∀ len, ¬ law false (List.replicate (len + 1) (Ev.use y false) ++ [.use x true]) x := by
  have p : law false [Ev.use x true] y := (part_ways x y ne).2
  intro len
  exact fun q => ne.symm ((finish _ (base_both false) _ y p len x).1 q)

/-- **Under title the evidence is kept**: whatever the others do, the first user alone may use the thing again, until it lets go itself. -/
theorem evidence_kept (x : R) : ∀ l : List (Ev R), Ev.quit x ∉ l → ∀ y, law true (l ++ [.use x true]) y ↔ y = x := by
  intro l
  induction l with
  | nil => intro _ y; simp [law]
  | cons e l ih =>
    intro n y
    have i := ih fun m => n (List.mem_cons_of_mem _ m)
    cases e with
    | use z last =>
      by_cases e : z = x
      · subst e; simp [List.cons_append, law, i]
      · have q : ¬ law true (l ++ [.use x true]) z := fun q => e ((i z).1 q)
        simp only [List.cons_append, law, q, false_and, false_or, not_false_eq_true, true_and]; exact i y
    | quit z =>
      have q : ¬ law true (l ++ [.use x true]) z := fun q => n (by rw [(i z).1 q]; exact List.mem_cons_self ..)
      simp only [List.cons_append, law, q, false_or]; exact i y

end AE.Endpoint

/-! ## Title, loans and co-owners in one rule (#91)

#80–#82 and #88 were separate models. Here one rule for a good handles them together: taking up, stopping, giving up, handing over, lending and calling back, and admitting a
partner. It meets the conditions the joint model asks of a room (#71), in its own events: a thing nobody has used is open (`c_start`); a permitted use is its user's alone
(`c_secure`); a forbidden use changes nothing (`c_settled`); the last owner to give up its share leaves the thing open (`c_release`); handing it over leaves it to the receiver alone
(`c_gift`). It keeps what #82 and #88 showed: a guest alone may use a lent thing (`c_lend`), calling it back returns it (`c_fetch`), strangers are barred while it has an owner
(`c_stranger`), and a share lasts until given up, handed over or passed on (`c_share`). And where only uses and giving up happen, it is title as #83–#90 have it (`c_plain`). What this doesn't
do is put the rule into the joint model itself, whose events have no loans or partners: there the bodies and the open room would have to be carried over as well. -/

namespace AE.Combined

variable {R : Type} [DecidableEq R]

structure St (R : Type) where
  owners : List R
  guest : Option R
  user : Option R

inductive Ev (R : Type) where
  | use (x : R)
  | stop (x : R)
  | quit (x : R)
  | give (x y : R)
  | lend (x y : R)
  | fetch (x : R)
  | admit (x y : R)
  /-- all the owners together admit another; the order they are named in doesn't matter (#108) -/
  | join (xs : List R) (y : R)
  /-- one co-owner passes its share on -/
  | pass (x y : R)

def step : Ev R → St R → St R
  | .use z, s =>
    if s.owners = [] then ⟨[z], none, some z⟩
    else if s.guest = some z ∧ s.user = none then ⟨s.owners, s.guest, some z⟩
    else if s.guest = none ∧ s.user = none ∧ z ∈ s.owners then ⟨s.owners, none, some z⟩
    else s
  | .stop z, s => if s.user = some z then ⟨s.owners, s.guest, none⟩ else s
  | .quit z, s =>
    if z ∈ s.owners then (if s.owners.erase z = [] then ⟨[], none, none⟩ else ⟨s.owners.erase z, s.guest, if s.user = some z then none else s.user⟩)
    else if s.guest = some z then ⟨s.owners, none, if s.user = some z then none else s.user⟩
    else s
  | .give x y, s => if s.owners = [x] ∧ s.guest = none then ⟨[y], none, none⟩ else s
  | .lend x y, s => if s.owners = [x] ∧ y ≠ x then ⟨[x], some y, none⟩ else s
  | .fetch x, s => if s.owners = [x] then ⟨[x], none, none⟩ else s
  | .admit x y, s => if s.owners = [x] ∧ y ≠ x ∧ s.guest = none then ⟨[x, y], none, s.user⟩ else s
  | .join xs y, s => if s.owners.Perm xs ∧ xs ≠ [] ∧ y ∉ xs ∧ s.guest = none then ⟨s.owners ++ [y], none, s.user⟩ else s
  | .pass x y, s =>
    if x ∈ s.owners ∧ y ∉ s.owners ∧ s.guest = none then
      ⟨s.owners.map (fun z => if z = x then y else z), none, if s.user = some x then none else s.user⟩
    else s

def st : List (Ev R) → St R
  | [] => ⟨[], none, none⟩
  | e :: h => step e (st h)

def mayS (s : St R) (y : R) : Prop :=
  s.owners = [] ∨ match s.guest with
    | some g => y = g
    | none => y ∈ s.owners ∧ (s.user = none ∨ s.user = some y)

def may (h : List (Ev R)) (y : R) : Prop := mayS (st h) y

theorem c_start (y : R) : may [] y := Or.inl rfl

/-- **A permitted use is its user's alone.** -/
theorem c_secure (h : List (Ev R)) (x : R) (p : may h x) (y : R) : may (.use x :: h) y ↔ y = x := by
  unfold may at *
  simp only [st]
  generalize st h = s at *
  obtain ⟨o, g, u⟩ := s
  by_cases e : o = []
  · subst e; simp [step, mayS, eq_comm]
  · rcases p with p | p
    · exact absurd p e
    · cases g with
      | some g =>
        subst p
        by_cases n : u = none
        · subst n; simp [step, mayS, e]
        · simp [step, mayS, e, n]
      | none =>
        change _ ∈ _ ∧ _ at p
        obtain ⟨m, q | q⟩ := p
        · subst q; simp [step, mayS, e, m]; exact ⟨fun k => by simp_all, fun k => by simp_all⟩
        · subst q; simp [step, mayS, e, m]; exact ⟨fun k => by simp_all, fun k => by simp_all⟩

/-- **A forbidden use changes nothing.** -/
theorem c_settled (h : List (Ev R)) (x : R) (p : ¬ may h x) : st (.use x :: h) = st h := by
  unfold may at p
  simp only [st]
  generalize st h = s at *
  obtain ⟨o, g, u⟩ := s
  have e : o ≠ [] := fun e => p (Or.inl e)
  simp only [step, e, ite_false]
  have a : ¬ (g = some x ∧ u = none) := by
    rintro ⟨rfl, _⟩; exact p (Or.inr rfl)
  have b : ¬ (g = none ∧ u = none ∧ x ∈ o) := by
    rintro ⟨rfl, rfl, m⟩; exact p (Or.inr ⟨m, Or.inl rfl⟩)
  simp only [ite_eq_right a, ite_eq_right b]

/-- **The last owner to give up its share leaves the thing open.** -/
theorem c_release (h : List (Ev R)) (x : R) (o : (st h).owners = [x]) (y : R) : may (.quit x :: h) y := by
  left; simp [st, step, o]

/-- **Handing it over leaves it to the receiver alone.** -/
theorem c_gift (h : List (Ev R)) (x z : R) (o : (st h).owners = [x]) (g : (st h).guest = none) (y : R) : may (.give x z :: h) y ↔ y = z := by
  simp [may, st, step, o, g, mayS]

/-- A guest alone may use a lent thing. -/
theorem c_lend (h : List (Ev R)) (x z : R) (ne : z ≠ x) (o : (st h).owners = [x]) (y : R) : may (.lend x z :: h) y ↔ y = z := by
  simp [may, st, step, o, ne, mayS]

/-- Calling it back returns it to the owner alone. -/
theorem c_fetch (h : List (Ev R)) (x : R) (o : (st h).owners = [x]) (y : R) : may (.fetch x :: h) y ↔ y = x := by
  simp [may, st, step, o, mayS]

/-- **Strangers are barred while it has an owner.** -/
theorem c_stranger (h : List (Ev R)) (y : R) (o : (st h).owners ≠ []) (n : y ∉ (st h).owners) (g : (st h).guest ≠ some y) : ¬ may h y := by
  unfold may mayS
  rintro (p | p)
  · exact o p
  · cases e : (st h).guest with
    | some w => rw [e] at p g; exact g (by rw [p])
    | none => rw [e] at p; exact n p.1

/-- **A share lasts until it is given up or handed over.** -/
theorem c_share (x : R) (h : List (Ev R)) (m : x ∈ (st h).owners) : ∀ l : List (Ev R), Ev.quit x ∉ l → (∀ y, Ev.give x y ∉ l) → (∀ y, Ev.pass x y ∉ l) →
    x ∈ (st (l ++ h)).owners := by
  intro l
  induction l with
  | nil => intros; exact m
  | cons e l ih =>
    intro nq ng np
    have i := ih (fun k => nq (List.mem_cons_of_mem _ k)) (fun y k => ng y (List.mem_cons_of_mem _ k)) fun y k => np y (List.mem_cons_of_mem _ k)
    have ne : (st (l ++ h)).owners ≠ [] := fun e => by rw [e] at i; cases i
    simp only [List.cons_append, st]
    generalize st (l ++ h) = s at i ne
    cases e with
    | use z => simp only [step, ne, ite_false]; split <;> (try split) <;> assumption
    | stop z => simp only [step]; split <;> assumption
    | quit z =>
      have zx : z ≠ x := fun e => nq (e ▸ List.mem_cons_self ..)
      have k : x ∈ s.owners.erase z := (List.mem_erase_of_ne (Ne.symm zx)).2 i
      simp only [step]
      split
      · split
        · next c => rw [c] at k; cases k
        · exact k
      · split <;> assumption
    | give a b =>
      simp only [step]
      split
      · next c =>
        have : a = x := by rw [c.1] at i; exact (List.mem_singleton.1 i).symm
        exact absurd (this ▸ List.mem_cons_self ..) (ng b)
      · exact i
    | lend a b => simp only [step]; split
                  · next c => rw [c.1] at i; exact i
                  · exact i
    | fetch a => simp only [step]; split
                 · next c => rw [c] at i; exact i
                 · exact i
    | admit a b => simp only [step]; split
                   · next c => rw [c.1] at i; simp at i; simp [i]
                   · exact i
    | join xs b => simp only [step]; split
                   · exact List.mem_append_left _ i
                   · exact i
    | pass a b =>
      have ax : a ≠ x := fun e => np b (e ▸ List.mem_cons_self ..)
      simp only [step]; split
      · exact List.mem_map.2 ⟨x, i, by simp [Ne.symm ax]⟩
      · exact i

/-- Uses and giving up, as #83–#90 read them. -/
def plain : AE.Endpoint.Ev R → Ev R
  | .use x _ => .use x
  | .quit x => .quit x

/-- **Where only uses and giving up happen, the rule is title.** -/
theorem c_plain : ∀ (h : List (AE.Endpoint.Ev R)) y, may (h.map plain) y ↔ AE.Endpoint.law true h y := by
  have inv : ∀ h : List (AE.Endpoint.Ev R), (st (h.map plain) = ⟨[], none, none⟩ ∧ ∀ y, AE.Endpoint.law true h y) ∨
      ∃ o, st (h.map plain) = ⟨[o], none, some o⟩ ∧ ∀ y, AE.Endpoint.law true h y ↔ y = o := by
    intro h
    induction h with
    | nil => exact Or.inl ⟨rfl, fun _ => trivial⟩
    | cons e h ih =>
      cases e with
      | use z last =>
        rcases ih with ⟨s, a⟩ | ⟨o, s, a⟩
        · refine Or.inr ⟨z, by simp [List.map_cons, st, plain, s, step], fun y => ?_⟩
          simp [AE.Endpoint.law, a]
        · by_cases zo : z = o
          · subst zo
            refine Or.inr ⟨z, by simp [List.map_cons, st, plain, s, step], fun y => ?_⟩
            simp only [AE.Endpoint.law, a]
            simp
          · refine Or.inr ⟨o, by simp [List.map_cons, st, plain, s, step, zo], fun y => ?_⟩
            simp only [AE.Endpoint.law, a, zo]
            simp
      | quit z =>
        rcases ih with ⟨s, a⟩ | ⟨o, s, a⟩
        · exact Or.inl ⟨by simp [List.map_cons, st, plain, s, step], fun y => Or.inl (a z)⟩
        · by_cases zo : z = o
          · subst zo; exact Or.inl ⟨by simp [List.map_cons, st, plain, s, step], fun y => Or.inl ((a z).2 rfl)⟩
          · refine Or.inr ⟨o, by simp [List.map_cons, st, plain, s, step, zo], fun y => ?_⟩
            simp only [AE.Endpoint.law, a, zo, false_or]
  intro h y
  rcases inv h with ⟨s, a⟩ | ⟨o, s, a⟩
  · simp [may, s, mayS, a y]
  · rw [a y]; simp [may, s, mayS, eq_comm]

end AE.Combined

/-! ## Rival first allocations, and the open start (#92)

The uniqueness results (#66, #80, #81) have conditions that never say who was first. Priority still comes from one of them, that a thing nobody has used is open to all (*open
start*), with security of the first permitted use. Here three rivals for the first allocation are run against the conditions of #66, and the open start is traced to what it rests on.
* A *lottery* gives the thing to a drawn robot before anyone uses it. It meets every condition but the open start (`lottery_meets`, `lottery_fails_start`), and it isn't impartial:
  renaming robots changes who wins (`lottery_partial`).
* *Greatest productive use* lets whoever would use the thing better take it from its user. It fails security (`productive_insecure`), and which use is better isn't something others can
  tell from the history (R25).
* *Equal shares*, everyone a co-owner of what nobody has used, meets the open start. It fails instead in the pauses: a partner may take the thing whenever its user pauses, so an act
  that pauses can't be finished (`equal_shares_cut`, as #81's occupancy rule with no grace).
* The open start itself: an impartial rule admits all or none to a thing nobody has used (`all_or_none`). So the open start follows from impartiality, except against *none*: nobody
  may ever take up what nobody has used. That rule meets every other condition and is impartial (`none_rival`). What excludes it is a presumption of liberty, that an act which takes
  nothing from anyone is permitted (de Jasay, as Kinsella quotes him, KC2), and that is the premise the open start comes to. -/

namespace AE.Rivals

open AE.Settled

variable {R : Type} [DecidableEq R]

/-- A lottery: `a` drawn as owner before anyone has used the thing, and otherwise as title. -/
def lottery (a : R) : Law R := fun h y => AE.rFrom a h = some y ∨ AE.rFrom a h = none

theorem lottery_fails_start (a y : R) (ne : y ≠ a) : ¬ lottery a [] y := by
  rintro (p | p)
  · exact ne (Option.some.inj p).symm
  · cases p

/-- **The lottery meets every condition of #66 but the open start.** -/
theorem lottery_meets (a : R) :
    (∀ h x, lottery a h x → ∀ y, lottery a (some x :: h) y ↔ y = x) ∧
    (∀ h x, ¬ lottery a h x → ∀ y, lottery a (some x :: h) y ↔ lottery a h y) ∧
    (∀ h x, AE.holder h = some x → lottery a h x → ∀ y, lottery a (none :: h) y) ∧
    (∀ h, (∀ x, AE.holder h = some x → ¬ lottery a h x) → ∀ y, lottery a (none :: h) y ↔ lottery a h y) := by
  refine ⟨fun h x p y => ?_, fun h x p y => ?_, fun h x e p y => ?_, fun h n y => ?_⟩
  · have e : AE.rFrom a (some x :: h) = some x := by rcases p with q | q <;> simp [AE.rFrom, q]
    simp [lottery, e, eq_comm]
  · have q1 : ¬ some x = AE.rFrom a h := fun e => p (Or.inl e.symm)
    have q2 : ¬ AE.rFrom a h = none := fun e => p (Or.inr e)
    have e : AE.rFrom a (some x :: h) = AE.rFrom a h := by simp [AE.rFrom, q1, q2]
    simp [lottery, e]
  · right
    rcases p with q | q <;> simp [AE.rFrom, q, e]
  · have e : AE.rFrom a (none :: h) = AE.rFrom a h := by
      by_cases z : AE.rFrom a h = none
      · simp [AE.rFrom, z]
      · have z1 : ¬ none = AE.rFrom a h := fun q => z q.symm
        have z2 : ¬ AE.holder h = AE.rFrom a h := by
          intro q
          cases w : AE.holder h with
          | none => exact z (q.symm.trans w)
          | some x => exact n x w (Or.inl (q.symm.trans w))
        simp [AE.rFrom, z, z1, z2]
    simp [lottery, e]

/-- What nobody has used, treated alike for every renaming of the robots. -/
def ImpartialStart (L : Law R) : Prop := ∀ σ : R → R, Function.Injective σ → ∀ y, L [] (σ y) ↔ L [] y

/-- **An impartial rule admits all or none to what nobody has used.** -/
theorem all_or_none (L : Law R) (imp : ImpartialStart L) : (∀ y, L [] y) ∨ ∀ y, ¬ L [] y := by
  by_cases p : ∃ y, L [] y
  · obtain ⟨y, p⟩ := p
    refine Or.inl fun z => ?_
    have k := imp (AE.Peace.swap y z) (AE.Peace.swap_injective y z) y
    simp only [AE.Peace.swap, ite_true] at k
    exact k.2 p
  · exact Or.inr fun y q => p ⟨y, q⟩

/-- So the lottery isn't impartial. -/
theorem lottery_partial (a b : R) (ne : b ≠ a) : ¬ ImpartialStart (lottery a) := by
  intro imp
  rcases all_or_none _ imp with p | p
  · exact lottery_fails_start a b ne (p b)
  · exact p a (Or.inl rfl)

omit [DecidableEq R] in
/-- **Nobody may take up what nobody has used**: it meets every other condition of #66 and is impartial. -/
theorem none_rival :
    (∀ h x, (fun _ _ => False : Law R) h x → ∀ y, (fun _ _ => False : Law R) (some x :: h) y ↔ y = x) ∧
    (∀ h x, ¬ (fun _ _ => False : Law R) h x → ∀ y, (fun _ _ => False : Law R) (some x :: h) y ↔ (fun _ _ => False : Law R) h y) ∧
    (∀ h x, AE.holder h = some x → (fun _ _ => False : Law R) h x → ∀ y, (fun _ _ => False : Law R) (none :: h) y) ∧
    (∀ h, (∀ x, AE.holder h = some x → ¬ (fun _ _ => False : Law R) h x) → ∀ y, (fun _ _ => False : Law R) (none :: h) y ↔ (fun _ _ => False : Law R) h y) ∧
    ImpartialStart (fun _ _ => False : Law R) :=
  ⟨fun _ _ p => p.elim, fun _ _ _ _ => Iff.rfl, fun _ _ _ p => p.elim, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

/-- Greatest productive use: whoever would use the thing better than its present user may take it. -/
def productive (v : R → Nat) : Law R := fun h y => match AE.holder h with
  | none => True
  | some x => y = x ∨ v x < v y

omit [DecidableEq R] in
/-- **It fails security**: a better user may take the thing while its first user is using it. -/
theorem productive_insecure (v : R → Nat) (x y : R) (ne : y ≠ x) (lt : v x < v y) :
    productive v [] x ∧ productive v [some x] y ∧ ¬ ∀ h x, productive v h x → ∀ y, productive v (some x :: h) y ↔ y = x :=
  ⟨trivial, Or.inr lt, fun u => ne ((u [] x trivial y).1 (Or.inr lt))⟩

omit [DecidableEq R] in
/-- **Equal shares can't be finished with pauses**: if any co-owner may take the thing up whenever its user pauses, some act is cut off. It is #81's occupancy rule with no
grace (`unused 0`). -/
theorem equal_shares_cut (x y : R) (ne : y ≠ x) :
    (∀ z : R, AE.Lapse.law (AE.Lapse.unused 0) [] z) ∧ ¬ AE.Lapse.Finish (AE.Lapse.law (R := R) (AE.Lapse.unused 0)) :=
  ⟨fun _ => trivial, (AE.Lapse.unused_cuts 0 x y ne).2⟩

end AE.Rivals

/-! ## The one model, with loans and co-owners (#93)

The one model (#71) has, for every room but the open one, a rule over three steps: use, letting go and handing over. Here the rule of #91 takes its place, so that rooms may
also be lent and called back, shared by co-owners and stopped using. Bodies, force against a robot holding what isn't its, and the open room by turns are as in #71, and
who is arguing makes no difference, so the conditions there are kept as they were (`m_body`, `m_bodySecure`, `m_enforce`, `m_chance`); the conditions for rooms hold in the
new events (`m_start`, `m_secure`, `m_settled`, `m_idle`, `m_release`, `m_gift`), and so do loans and co-owners (`m_lend`, `m_fetch`, `m_stranger`). Where only #71's steps
happen, the new rule for a room says what #71's does (`m_extends`), so this model extends that one rather than competing with it. Who holds a thing, as against who may
use it, is followed by `hold`. -/

namespace AE.Merged

open AE.Combined (st mayS may c_secure c_settled c_release c_gift c_lend c_fetch c_stranger)

variable {R K : Type} [DecidableEq R] [DecidableEq K]

abbrev Res := AE.Silent.Res

/-- In a round, each resource has at most one event. -/
abbrev Rnd (R K : Type) := Res R K → Option (AE.Combined.Ev R)

/-- The events of one resource, newest first. -/
def evs (j : Res R K) : List (Rnd R K) → List (AE.Combined.Ev R)
  | [] => []
  | g :: h => match g j with
    | none => evs j h
    | some e => e :: evs j h

/-- Who has it in hand. Only physical events move it: a use takes hold, and stopping, giving up, handing over or lending lets go. A recall (`fetch`) is a
change of permission, not of hand (#106). -/
def hold : List (AE.Combined.Ev R) → Option R
  | [] => none
  | .use x :: _ => some x
  | .stop x :: h => if hold h = some x then none else hold h
  | .quit x :: h => if hold h = some x then none else hold h
  | .give x y :: h => if hold h = some x then some y else hold h
  | .lend x y :: h => if hold h = some x then some y else hold h
  | .fetch _ :: h => hold h
  | .admit _ _ :: h => hold h
  | .join _ _ :: h => hold h
  | .pass x y :: h => if hold h = some x then some y else hold h

/-- `x` has in hand a room it may not use. -/
def Wrong (k0 : K) (h : List (Rnd R K)) (x : R) : Prop :=
  ∃ k, k ≠ k0 ∧ hold (evs (.good k) h) = some x ∧ ¬ may (evs (.good k) h) x

/-- Everyone its body, the open room by turns, the others by the rule of #91. -/
def law (π : R → Nat) (k0 : K) : List (Rnd R K) → Res R K → R → Prop
  | h, .body x, y => y = x ∨ Wrong k0 h x
  | h, .good k, y => if k = k0 then π y = AE.Room.turn h.length else may (evs (.good k) h) y

variable (π : R → Nat) (k0 : K)

theorem m_body (h : List (Rnd R K)) (x : R) : law π k0 h (.body x) x := Or.inl rfl

theorem m_bodySecure (h : List (Rnd R K)) (x y : R) (n : ¬ Wrong k0 h x) (p : law π k0 h (.body x) y) : y = x :=
  p.resolve_right n

theorem m_enforce (h : List (Rnd R K)) (x : R) (w : Wrong k0 h x) (y : R) : law π k0 h (.body x) y := Or.inr w

theorem m_start (k : K) (ne : k ≠ k0) (y : R) : law π k0 [] (.good k) y := by
  simp only [law, ne, ite_false]; exact AE.Combined.c_start y

theorem m_secure (k : K) (ne : k ≠ k0) (h : List (Rnd R K)) (g : Rnd R K) (x : R) (e : g (.good k) = some (.use x))
    (p : law π k0 h (.good k) x) (y : R) : law π k0 (g :: h) (.good k) y ↔ y = x := by
  simp only [law, ne, ite_false, evs, e] at p ⊢; exact c_secure _ x p y

theorem m_settled (k : K) (ne : k ≠ k0) (h : List (Rnd R K)) (g : Rnd R K) (x : R) (e : g (.good k) = some (.use x))
    (p : ¬ law π k0 h (.good k) x) (y : R) : law π k0 (g :: h) (.good k) y ↔ law π k0 h (.good k) y := by
  simp only [law, ne, ite_false, evs, e] at p ⊢; simp only [may]; rw [c_settled _ x p]

theorem m_idle (k : K) (ne : k ≠ k0) (h : List (Rnd R K)) (g : Rnd R K) (e : g (.good k) = none) (y : R) :
    law π k0 (g :: h) (.good k) y ↔ law π k0 h (.good k) y := by
  simp only [law, ne, ite_false, evs, e]

theorem m_release (k : K) (ne : k ≠ k0) (h : List (Rnd R K)) (g : Rnd R K) (x : R) (e : g (.good k) = some (.quit x))
    (o : (st (evs (.good k) h)).owners = [x]) (y : R) : law π k0 (g :: h) (.good k) y := by
  simp only [law, ne, ite_false, evs, e]; exact c_release _ x o y

theorem m_gift (k : K) (ne : k ≠ k0) (h : List (Rnd R K)) (g : Rnd R K) (x z : R) (e : g (.good k) = some (.give x z))
    (o : (st (evs (.good k) h)).owners = [x]) (n : (st (evs (.good k) h)).guest = none) (y : R) :
    law π k0 (g :: h) (.good k) y ↔ y = z := by
  simp only [law, ne, ite_false, evs, e]; exact c_gift _ x z o n y

theorem m_lend (k : K) (ne : k ≠ k0) (h : List (Rnd R K)) (g : Rnd R K) (x z : R) (zx : z ≠ x) (e : g (.good k) = some (.lend x z))
    (o : (st (evs (.good k) h)).owners = [x]) (y : R) : law π k0 (g :: h) (.good k) y ↔ y = z := by
  simp only [law, ne, ite_false, evs, e]; exact c_lend _ x z zx o y

theorem m_fetch (k : K) (ne : k ≠ k0) (h : List (Rnd R K)) (g : Rnd R K) (x : R) (e : g (.good k) = some (.fetch x))
    (o : (st (evs (.good k) h)).owners = [x]) (y : R) : law π k0 (g :: h) (.good k) y ↔ y = x := by
  simp only [law, ne, ite_false, evs, e]; exact c_fetch _ x o y

theorem m_stranger (k : K) (ne : k ≠ k0) (h : List (Rnd R K)) (y : R) (o : (st (evs (.good k) h)).owners ≠ [])
    (n : y ∉ (st (evs (.good k) h)).owners) (g : (st (evs (.good k) h)).guest ≠ some y) : ¬ law π k0 h (.good k) y := by
  simp only [law, ne, ite_false]; exact c_stranger _ y o n g

omit [DecidableEq K] in
theorem m_stranger_holds (h : List (Rnd R K)) (x : R) (k : K) (ne : k ≠ k0) (c : hold (evs (.good k) h) = some x)
    (n : ¬ may (evs (.good k) h) x) : Wrong k0 h x := ⟨k, ne, c, n⟩

def upto (ω : Nat → Rnd R K) : Nat → List (Rnd R K)
  | 0 => []
  | n + 1 => ω n :: upto ω n

omit [DecidableEq R] [DecidableEq K] in
theorem upto_length (ω : Nat → Rnd R K) : ∀ n, (upto ω n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (upto_length ω n)

/-- **Everyone still has a chance**: whatever happens, there is a later time from which the open room is its own for as long as it needs. -/
theorem m_chance (inj : Function.Injective π) (ω : Nat → Rnd R K) (x : R) (t len : Nat) :
    ∃ s k, t ≤ s ∧ ∀ i, i < len → ∀ y, law π k0 (upto ω (s + i)) (.good k) y ↔ y = x := by
  let m := π x + t + len
  have hm : m < 2 ^ m := Nat.lt_two_pow_self
  let b := 2 ^ m + π x
  have hb : b < 2 ^ b := Nat.lt_two_pow_self
  refine ⟨2 ^ b, k0, by omega, fun i hi y => ?_⟩
  have e1 : (2 ^ b + i).log2 = b := AE.Room.log2_block b i (by omega)
  have e2 : b.log2 = m := AE.Room.log2_block m (π x) (by omega)
  have e : AE.Room.turn (2 ^ b + i) = π x := by simp only [AE.Room.turn, e1, e2]; omega
  simp only [law, ite_true, upto_length, e]
  exact ⟨fun h => inj h, fun h => h ▸ rfl⟩

/-- #71's steps for a room, as events of #91: letting go is giving up, and handing over is by whoever has it in hand. -/
def tr : List (AE.Whole.Step R) → List (AE.Combined.Ev R)
  | [] => []
  | .use x :: h => .use x :: tr h
  | .leave :: h => match AE.Whole.ctrl h with
    | none => tr h
    | some x => .quit x :: tr h
  | .give z :: h => match AE.Whole.ctrl h with
    | none => tr h
    | some x => .give x z :: tr h

omit [DecidableEq K] in
/-- **It extends the one model**: on #71's steps, the rule for a room says what #71's does. -/
theorem m_extends : ∀ (t : List (AE.Whole.Step R)) y, may (tr t) y ↔ AE.Whole.opens AE.Whole.title t y := by
  have inv : ∀ t : List (AE.Whole.Step R),
      (st (tr t) = ⟨[], none, none⟩ ∧ AE.Whole.title t = none ∧ AE.Whole.ctrl t = none) ∨
      ∃ o u, st (tr t) = ⟨[o], none, u⟩ ∧ (u = none ∨ u = some o) ∧ AE.Whole.title t = some o := by
    intro t
    induction t with
    | nil => exact Or.inl ⟨rfl, rfl, rfl⟩
    | cons s t ih =>
      cases s with
      | use z =>
        rcases ih with ⟨a, b, _⟩ | ⟨o, u, a, b, c⟩
        · exact Or.inr ⟨z, some z, by simp [tr, st, a, AE.Combined.step], Or.inr rfl, by simp [AE.Whole.title, b]⟩
        · have tz : AE.Whole.title (.use z :: t) = some o := by simp [AE.Whole.title, c]
          by_cases zo : z = o
          · subst zo
            exact Or.inr ⟨z, some z, by rcases b with b | b <;> simp [tr, st, a, AE.Combined.step, b], Or.inr rfl, tz⟩
          · exact Or.inr ⟨o, u, by simp [tr, st, a, AE.Combined.step, zo], b, tz⟩
      | leave =>
        rcases ih with ⟨a, b, c⟩ | ⟨o, u, a, b, c⟩
        · exact Or.inl ⟨by simp [tr, c, a], by simp [AE.Whole.title, b, c], rfl⟩
        · cases e : AE.Whole.ctrl t with
          | none => exact Or.inr ⟨o, u, by simp [tr, e, a], b, by simp [AE.Whole.title, c, e]⟩
          | some x =>
            by_cases xo : x = o
            · subst xo; exact Or.inl ⟨by simp [tr, e, st, a, AE.Combined.step], by simp [AE.Whole.title, c, e], rfl⟩
            · have q : x ∉ [o] := by simp [xo]
              exact Or.inr ⟨o, u, by simp [tr, e, st, a, AE.Combined.step, xo], b, by simp [AE.Whole.title, c, e, xo]⟩
      | give z =>
        rcases ih with ⟨a, b, c⟩ | ⟨o, u, a, b, c⟩
        · exact Or.inl ⟨by simp [tr, c, a], by simp [AE.Whole.title, b, c], by simp [AE.Whole.ctrl, c]⟩
        · cases e : AE.Whole.ctrl t with
          | none => exact Or.inr ⟨o, u, by simp [tr, e, a], b, by simp [AE.Whole.title, c, e]⟩
          | some x =>
            by_cases xo : x = o
            · subst xo; exact Or.inr ⟨z, none, by simp [tr, e, st, a, AE.Combined.step], Or.inl rfl, by simp [AE.Whole.title, c, e]⟩
            · exact Or.inr ⟨o, u, by simp [tr, e, st, a, AE.Combined.step, Ne.symm xo], b, by simp [AE.Whole.title, c, e, Ne.symm xo]⟩
  intro t y
  rcases inv t with ⟨a, b, _⟩ | ⟨o, u, a, b, c⟩
  · simp [may, a, mayS, AE.Whole.opens, b]
  · simp only [may, a, mayS, AE.Whole.opens, c]
    rcases b with b | b <;> subst b <;> simp [eq_comm]

end AE.Merged

/-! ## A ground for the exemption (#94)

Taken alone, the test protects the aggressor's body, so defence needed a further reading, the exemption (R7): an aggressor can't object to force up to its act's degree,
while it acts. Here R7 is derived instead, from the test and one claim about action (F10): force against an act falls first on the act, so force up to the act's degree,
while it lasts, takes only the act, and any more spills onto the rest of the aggressor's body. Since the act uses the victim's means, not the aggressor's (F1), no dialogue of
the aggressor's presupposes it, and the test, which protects what a dialogue presupposes, protects only what the force spills onto. So a reading of defence passes the test
exactly when it spills nothing (`clean_iff`), the exemption that spills nothing is at most R7 (`exemption_bound`), and with enforceability (R6) it is R7 and defence is
proportionate (`clean_unique`, `exemption_derived`). The rival durations, the lasting exemption (R7′) and restraint until settlement (R7‴), both spill: once the act is over,
all of their force falls on a body that is doing nothing wrong (`lasting_spills`, `restraint_spills`). So F10 also chooses among the readings of the duration, which the test
alone left open. What moves is the premise: proportion is no longer in a normative reading but in a claim about what force does, which can be disputed (a blow can't be
measured out to the act it stops). Enforceability (R6) stays a premise. -/

namespace AE.Spill

open AE.Force (defence estoppel PassesNow Enforces PassesW EnforceableW window now_unique)

/-- How much of a force of degree `d`, against an act of degree `k`, falls on anything but the act (F10). -/
def spill (k d : Nat) : Nat := d - k

/-- A reading of defence that, after any history of aggression, spills nothing. -/
def Clean (g : List Nat → Nat) : Prop := ∀ ks, spill (defence ks) (g ks) = 0

/-- **The test, read through F10, is the exemption while it acts.** -/
theorem clean_iff (g : List Nat → Nat) : Clean g ↔ PassesNow g := by
  unfold Clean PassesNow spill
  exact ⟨fun h ks => by have := h ks; omega, fun h ks => by have := h ks; omega⟩

/-- **With enforceability, proportionate defence alone.** -/
theorem clean_unique (g : List Nat → Nat) : Clean g ∧ Enforces g ↔ g = defence := by
  rw [clean_iff]; exact now_unique g

/-- An exemption that spills nothing is at most the act's degree. -/
theorem exemption_bound (e : Nat → Nat) : (∀ k, spill k (e k) = 0) ↔ ∀ k, e k ≤ k := by
  unfold spill; exact ⟨fun h k => by have := h k; omega, fun h k => by have := h k; omega⟩

/-- **The exemption derived**: if some reading passes with an exemption that spills nothing and is enforceable, the exemption is the act's degree, and so is the reading. -/
theorem exemption_derived (e f : Nat → Nat) (c : ∀ k, spill k (e k) = 0) (p : PassesW f e ∧ EnforceableW f) : e = id ∧ f = id := by
  have w := (window f e).1 p
  have b := (exemption_bound e).1 c
  exact ⟨funext fun k => by have := w k; have := b k; simp only [id]; omega,
    funext fun k => by have := w k; have := b k; simp only [id]; omega⟩

/-- **The lasting exemption spills**: a robot that struck once and then stopped is struck back with nothing left to stop. -/
theorem lasting_spills : ¬ Clean estoppel := by
  intro h; have := h [0, 1]; simp [spill, estoppel, defence] at this

/-- **So does restraint until settlement.** -/
theorem restraint_spills : ∃ l, spill (AE.Force.nowS l) (AE.Force.incap l) ≠ 0 :=
  ⟨[(0, false), (1, false)], by simp [spill, AE.Force.incap, AE.Force.untilS, AE.Force.nowS, AE.Force.unsettled, defence]⟩

end AE.Spill

/-! ## The presumption of liberty (#95)

#92 traced the open start to a presumption of liberty: an act that takes nothing a justified rule protects is permitted. Here it is stated (R26) and used. For one good,
it says that a robot may use the thing whenever no one else may (`Liberty`). Title meets it (`possession_liberty`), and so does any rule of the form "this robot's, or
open" (`opens_liberty`), the lottery included (`lottery_liberty`). "Nobody may take up what nobody has used" fails it (`none_fails`). So liberty and impartiality
together give the open start (`open_start_derived`), and neither does alone: the lottery is free and partial, and "none" is impartial and unfree. -/

namespace AE.Liberty

open AE.Settled (Law possession)

variable {R : Type} [DecidableEq R]

/-- **The presumption of liberty**: whoever no one else's permission excludes may use the thing. -/
def Liberty (L : Law R) : Prop := ∀ h y, (∀ z, L h z → z = y) → L h y

omit [DecidableEq R] in
theorem opens_liberty (t : List (Option R) → Option R) : Liberty (fun h y => t h = some y ∨ t h = none) := by
  intro h y n
  cases e : t h with
  | none => exact Or.inr rfl
  | some o => exact Or.inl (by rw [n o (Or.inl e)])

theorem possession_liberty : Liberty (possession (R := R)) := opens_liberty _

theorem lottery_liberty (a : R) : Liberty (AE.Rivals.lottery a) := opens_liberty _

omit [DecidableEq R] in
theorem none_fails (y : R) : ¬ Liberty (fun _ _ => False : Law R) := fun l => l [] y (fun _ p => p.elim)

/-- **Liberty and impartiality give the open start.** -/
theorem open_start_derived (L : Law R) (l : Liberty L) (i : AE.Rivals.ImpartialStart L) : ∀ y, L [] y := by
  rcases AE.Rivals.all_or_none L i with p | p
  · exact p
  · intro y; exact absurd (l [] y fun z q => (p z q).elim) (p y)

end AE.Liberty

/-! ## F10 under strain (#96)

#94 derived the exemption from the test and F10, that force falls first on the act. Here F10 is put to the cases that strain it.
* *Lumpy force.* If force comes only in steps of `q`, the least force that stops an act of degree `k` is the first step at or above `k` (`least_stops`, `least_least`),
  and it spills less than one step (`least_spill`). It spills nothing exactly when `q` divides `k` (`least_exact`); otherwise no force both stops the act and spills
  nothing (`lumpy_conflict`), so the test and enforceability conflict again, as they did without an exemption. What survives is a weaker reading: the least force that
  stops the act. It still permits nothing once the act is over (`least_after`), so the verdicts against estoppel and late restraint stand; what is lost is exact
  proportion, which holds only for force as fine as the act.
* *A shield.* If force against the act falls on a third party, any force spills on a robot doing nothing wrong (`shield_spills`), so under the test no defence
  through an innocent shield passes, and an act of any degree can't be stopped that way (`shield_bars`). The test sides with the shield; the victim must be defended
  some other way or not at all.
So F10 holds exactly where force can be measured to the act and falls on the actor. Where it can't, the exemption must say what spill it allows, and that is a
normative reading again, for those cases only. -/

namespace AE.Strain

open AE.Spill (spill)

/-- The least force, in steps of `q`, that stops an act of degree `k`. -/
def least (q k : Nat) : Nat := q * ((k + q - 1) / q)

theorem least_stops (q k : Nat) (hq : 0 < q) : k ≤ least q k := by
  unfold least
  have := Nat.div_add_mod (k + q - 1) q
  have := Nat.mod_lt (k + q - 1) hq
  omega

theorem least_least (q k m : Nat) (hq : 0 < q) (s : k ≤ q * m) : least q k ≤ q * m := by
  unfold least
  apply Nat.mul_le_mul_left
  have : (k + q - 1) / q < m + 1 := by
    rw [Nat.div_lt_iff_lt_mul hq, Nat.succ_mul, Nat.mul_comm m q]; omega
  omega

theorem least_spill (q k : Nat) (hq : 0 < q) : spill k (least q k) < q := by
  unfold spill least
  have := Nat.div_add_mod (k + q - 1) q
  have := Nat.mod_lt (k + q - 1) hq
  omega

theorem least_exact (q k : Nat) (hq : 0 < q) : spill k (least q k) = 0 ↔ q ∣ k := by
  unfold spill least
  have d := Nat.div_add_mod (k + q - 1) q
  have l := Nat.mod_lt (k + q - 1) hq
  constructor
  · intro e; exact ⟨(k + q - 1) / q, by have := least_stops q k hq; unfold least at this; omega⟩
  · rintro ⟨c, rfl⟩
    have : (q * c + q - 1) / q = c :=
      Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.succ_mul, Nat.mul_comm c q]; omega)
    rw [this]; simp

/-- **Force in steps conflicts with the test**: an act of degree 1 against force in steps of 2 or more can't be stopped without spill. -/
theorem lumpy_conflict (q : Nat) (hq : 1 < q) : ¬ ∃ m, 1 ≤ q * m ∧ spill 1 (q * m) = 0 := by
  rintro ⟨m, s, e⟩
  unfold spill at e
  cases m with
  | zero => simp at s
  | succ m => rw [Nat.mul_succ] at e; omega

/-- The least force that stops an act permits nothing once it is over. -/
theorem least_after (q : Nat) : least q 0 = 0 := by
  unfold least; rcases q with _ | q
  · simp
  · simp [Nat.div_eq_of_lt (Nat.lt_succ_self q)]

/-- Behind a shield all force falls on the third party: it spills unless it is none. -/
theorem shield_spills (d : Nat) : spill 0 d = 0 ↔ d = 0 := by unfold spill; omega

/-- **No defence through an innocent shield**: force that spills nothing stops no act. -/
theorem shield_bars (k d : Nat) (pos : 0 < k) (c : spill 0 d = 0) : d < k := by
  have := (shield_spills d).1 c; omega

end AE.Strain

/-! ## A ground for enforceability (#97)

R6, that one may resist being silenced, was the last premise behind defence that #94 left standing. With F10 it follows from the presumption of liberty (R26):
force up to the act's degree, while it lasts, takes only the act, which nothing protects, so R26 permits it, to the victim and to anyone else alike (`FreeForce`).
A reading that permits all such force enforces (`liberty_enforces`); with the test it is proportionate defence and nothing else (`liberty_defence`); and a reading
that permits no force at all, which the test alone would allow, fails R26 (`none_unfree`). So defence now rests on the test, R26 and F10, and where F10 fails
(#96) R6 is needed again, and must say what spill it allows. -/

namespace AE.Enforce

open AE.Force (defence Enforces)
open AE.Spill (spill Clean clean_iff)

/-- R26 for force: whatever force spills nothing beyond the act is permitted, to anyone. -/
def FreeForce (g : List Nat → Nat) : Prop := ∀ ks d, spill (defence ks) d = 0 → d ≤ g ks

theorem liberty_enforces (g : List Nat → Nat) (l : FreeForce g) : Enforces g :=
  fun ks => l ks (defence ks) (by unfold spill; omega)

/-- **Defence from the test, R26 and F10.** -/
theorem liberty_defence (g : List Nat → Nat) : Clean g ∧ FreeForce g ↔ g = defence := by
  constructor
  · rintro ⟨c, l⟩
    exact (AE.Spill.clean_unique g).1 ⟨c, liberty_enforces g l⟩
  · rintro rfl
    exact ⟨(clean_iff _).2 fun _ => Nat.le_refl _, fun ks d s => by unfold spill at s; omega⟩

/-- Permitting no force passes the test, and fails R26. -/
theorem none_unfree : ¬ FreeForce (fun _ => 0) := by
  intro l; have := l [1] 1 (by simp [spill, defence]); simp at this

end AE.Enforce

/-! ## The merged model, finished for one round of work (#98)

#93 put #91's rule into the one model. Here its other results are carried over, as far as they go.
* *Everyone gets to argue* (`m_argues`), as in #71: whatever happens, some room is a robot's own for as long as it needs, and so is its body while it has in hand nothing
  it may not use.
* *What the conditions fix.* On #71's steps, every law that meets #71's conditions says what the merged rule says (`m_fixed_plain`). On the new events nothing like
  that can hold of permissions alone: a lent thing and a given one may permit the same robot now and part when the lender calls it back (`loan_needs_record`). A loan
  must be on record, as R25 asks of anything that changes what is permitted.
* *Loans and partners are separate institutions.* A rule that ignores lending meets the conditions for rooms and refuses the guest (`loans_apart`), and one that
  ignores admitting a partner refuses the partner (`partners_apart`). Neither follows from the rest: each is a use of an owner's title, by consent. -/

namespace AE.Combined

variable {R : Type} [DecidableEq R]

/-- The events a rule takes no notice of, dropped. -/
def keep (p : Ev R → Bool) (h : List (Ev R)) : List (Ev R) := h.filter fun e => !p e

omit [DecidableEq R] in
theorem keep_use (p : Ev R → Bool) (n : ∀ x, p (.use x) = false) (x : R) (h : List (Ev R)) :
    keep p (.use x :: h) = .use x :: keep p h := by simp [keep, n]

/-- A rule that drops some events but never a use still meets security and settledness. -/
theorem keep_meets (p : Ev R → Bool) (n : ∀ x, p (.use x) = false) :
    (∀ y, may (keep p []) y) ∧
    (∀ h x, may (keep p h) x → ∀ y, may (keep p (.use x :: h)) y ↔ y = x) ∧
    (∀ h x, ¬ may (keep p h) x → st (keep p (.use x :: h)) = st (keep p h)) :=
  ⟨fun y => c_start y, fun h x q y => by rw [keep_use p n]; exact c_secure _ x q y,
    fun h x q => by rw [keep_use p n]; exact c_settled _ x q⟩

def isLoan : Ev R → Bool
  | .lend _ _ | .fetch _ => true
  | _ => false

def isAdmit : Ev R → Bool
  | .admit _ _ => true
  | _ => false

/-- **Loans are a separate institution**: ignoring them meets the conditions, and refuses the guest. -/
theorem loans_apart (x z : R) (ne : z ≠ x) :
    may (keep isLoan [.lend x z, .use x]) x ∧ ¬ may (keep isLoan [.lend x z, .use x]) z ∧ ∀ y, may [.lend x z, .use x] y ↔ y = z := by
  refine ⟨?_, ?_, fun y => c_lend [.use x] x z ne (by simp [st, step]) y⟩ <;>
    simp [keep, isLoan, may, st, step, mayS, ne]

/-- **So are partners**: ignoring admission refuses the partner. -/
theorem partners_apart (x z : R) (ne : z ≠ x) :
    ¬ may (keep isAdmit [.admit x z, .stop x, .use x]) z ∧ may [.admit x z, .stop x, .use x] z := by
  constructor <;> simp [keep, isAdmit, may, st, step, mayS, ne]

/-- **A loan must be on record**: lent and given things can permit the same robot now and part when the lender calls the thing back. -/
theorem loan_needs_record (o g : R) (ne : g ≠ o) :
    (∀ y, may [.lend o g, .use o] y ↔ may [.use g] y) ∧ may [.fetch o, .lend o g, .use o] o ∧ ¬ may [.fetch o, .use g] o := by
  refine ⟨fun y => ?_, ?_, ?_⟩ <;> simp [may, st, step, mayS, ne, Ne.symm ne, eq_comm]

end AE.Combined

namespace AE.Merged

variable {R K : Type} [DecidableEq R] [DecidableEq K]

/-- **Everyone gets to argue**, in the merged model. -/
theorem m_argues (π : R → Nat) (k0 : K) (inj : Function.Injective π) (ω : Nat → Rnd R K) (x : R) (t len : Nat) :
    ∃ s k, t ≤ s ∧ ∀ i, i < len → ∀ y, (law π k0 (upto ω (s + i)) (.good k) y ↔ y = x) ∧
      (¬ Wrong k0 (upto ω (s + i)) x → (law π k0 (upto ω (s + i)) (.body x) y ↔ y = x)) := by
  obtain ⟨s, k, ts, p⟩ := m_chance π k0 inj ω x t len
  exact ⟨s, k, ts, fun i hi y => ⟨p i hi y, fun n => ⟨m_bodySecure π k0 _ x y n, fun e => by subst e; exact m_body π k0 _ _⟩⟩⟩

omit [DecidableEq K] in
/-- **On #71's steps the conditions fix it**: every law meeting #71's conditions says what the merged rule says. -/
theorem m_fixed_plain (k0 : K) (L : AE.Whole.Law R K) (c : ∀ i, AE.Whole.holds k0 L i) (a : R → Bool) (h : List (AE.Whole.Round R K))
    (k : K) (ne : k ≠ k0) (y : R) : L a h (.good k) y ↔ AE.Combined.may (tr (AE.Whole.track h (.good k))) y := by
  rw [m_extends]; exact (AE.Whole.fixed k0 L c a h).1 k ne y

end AE.Merged

/-! ## More owners, and title to uses, in one frame (#99)

*More owners.* #91 allowed two owners at most. Two events now lift that: all the owners together may admit another (`join`), and one co-owner may pass its own share on
(`pass`). A partner admitted by all may use the thing as they may (`c_join`); owners short of all admit no one (`join_unanimous`), since a new partner would share
what each of the others has. Passing a share puts the receiver in the giver's place and leaves every partner where it was, with as many owners as before (`c_pass`), so it
takes nothing from them.

*One frame.* The merged model (#93) took its rule for rooms from #91, but nothing about bodies, force or the open room depends on that rule. In `AE.Frame` the rule for
rooms, and who has each room in hand, are any whatever, and bodies, force against a robot that has in hand what it may not use, and the open room by turns still meet
their conditions (`f_body`, `f_bodySecure`, `f_enforce`, `f_chance`). The merged model is this frame with #91's rule (`merged_frame`). Title to uses (#80) is too
(`uses_fixed`): each room is a use of a thing, and its rule is first use, use by use, which the three conditions of #80 fix. So title to uses sits in the one
model with bodies, force and the open room. What isn't done is the two rules for rooms in one: loans and partners of uses. -/

namespace AE.Combined

variable {R : Type} [DecidableEq R]

/-- **A partner admitted by all may use it as they may.** -/
theorem c_join (h : List (Ev R)) (xs : List R) (z : R) (o : (st h).owners.Perm xs) (ne : xs ≠ []) (n : z ∉ xs) (g : (st h).guest = none)
    (u : (st h).user = none) (y : R) : may (.join xs z :: h) y ↔ y ∈ xs ∨ y = z := by
  simp [may, st, step, o, ne, n, g, u, mayS, o.mem_iff]

/-- **Owners short of all admit no one.** -/
theorem join_unanimous (h : List (Ev R)) (xs : List R) (z : R) (o : ¬ (st h).owners.Perm xs) : st (.join xs z :: h) = st h := by
  simp [st, step, o]

/-- **Passing a share takes nothing from the partners.** -/
theorem c_pass (h : List (Ev R)) (x z : R) (m : x ∈ (st h).owners) (n : z ∉ (st h).owners) (g : (st h).guest = none) :
    z ∈ (st (.pass x z :: h)).owners ∧ x ∉ (st (.pass x z :: h)).owners ∧
    (∀ w ∈ (st h).owners, w ≠ x → w ∈ (st (.pass x z :: h)).owners) ∧
    (st (.pass x z :: h)).owners.length = (st h).owners.length := by
  have zx : z ≠ x := fun e => n (e ▸ m)
  simp only [st, step, m, n, g, not_false_eq_true, and_self, ite_true]
  refine ⟨List.mem_map.2 ⟨x, m, by simp⟩, ?_, fun w k wx => List.mem_map.2 ⟨w, k, by simp [wx]⟩, by simp⟩
  intro k
  obtain ⟨w, k, e⟩ := List.mem_map.1 k
  by_cases wx : w = x
  · simp [wx] at e; exact zx e
  · simp [wx] at e

end AE.Combined

namespace AE.Frame

variable {R K ρ : Type} [DecidableEq K]

/-- A rule for rooms, any whatever, and who has each room in hand. -/
structure Rooms (R K ρ : Type) where
  view : List ρ → K → R → Prop
  hold : List ρ → K → Option R

def Wrong (k0 : K) (V : Rooms R K ρ) (h : List ρ) (x : R) : Prop :=
  ∃ k, k ≠ k0 ∧ V.hold h k = some x ∧ ¬ V.view h k x

def law (π : R → Nat) (k0 : K) (V : Rooms R K ρ) : List ρ → AE.Silent.Res R K → R → Prop
  | h, .body x, y => y = x ∨ Wrong k0 V h x
  | h, .good k, y => if k = k0 then π y = AE.Room.turn h.length else V.view h k y

variable (π : R → Nat) (k0 : K) (V : Rooms R K ρ)

theorem f_body (h : List ρ) (x : R) : law π k0 V h (.body x) x := Or.inl rfl

theorem f_bodySecure (h : List ρ) (x y : R) (n : ¬ Wrong k0 V h x) (p : law π k0 V h (.body x) y) : y = x := p.resolve_right n

theorem f_enforce (h : List ρ) (x : R) (w : Wrong k0 V h x) (y : R) : law π k0 V h (.body x) y := Or.inr w

def upto (ω : Nat → ρ) : Nat → List ρ
  | 0 => []
  | n + 1 => ω n :: upto ω n

omit [DecidableEq K] in
theorem upto_length (ω : Nat → ρ) : ∀ n, (upto ω n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (upto_length ω n)

/-- **Everyone has a chance, whatever the rule for rooms.** -/
theorem f_chance (inj : Function.Injective π) (ω : Nat → ρ) (x : R) (t len : Nat) :
    ∃ s k, t ≤ s ∧ ∀ i, i < len → ∀ y, law π k0 V (upto ω (s + i)) (.good k) y ↔ y = x := by
  let m := π x + t + len
  have hm : m < 2 ^ m := Nat.lt_two_pow_self
  let b := 2 ^ m + π x
  have hb : b < 2 ^ b := Nat.lt_two_pow_self
  refine ⟨2 ^ b, k0, by omega, fun i hi y => ?_⟩
  have e1 : (2 ^ b + i).log2 = b := AE.Room.log2_block b i (by omega)
  have e2 : b.log2 = m := AE.Room.log2_block m (π x) (by omega)
  have e : AE.Room.turn (2 ^ b + i) = π x := by simp only [AE.Room.turn, e1, e2]; omega
  simp only [law, ite_true, upto_length, e]
  exact ⟨fun h => inj h, fun h => h ▸ rfl⟩

/-- **The merged model is this frame with #91's rule.** -/
theorem merged_frame [DecidableEq R] : AE.Merged.law π k0 =
    law π k0 (⟨fun h k y => AE.Combined.may (AE.Merged.evs (.good k) h) y, fun h k => AE.Merged.hold (AE.Merged.evs (.good k) h)⟩ :
      Rooms R K (AE.Merged.Rnd R K)) := by
  funext h j y
  cases j <;> rfl

end AE.Frame

namespace AE.Uses

variable {R T U : Type} [DecidableEq R] [DecidableEq T] [DecidableEq U]

/-- A round: for each thing, at most one event of #80's kind. -/
abbrev Rnd (R T U : Type) := T → Option (AE.Scope.Ev R U)

def evs (t : T) : List (Rnd R T U) → List (AE.Scope.Ev R U)
  | [] => []
  | g :: h => match g t with
    | none => evs t h
    | some e => e :: evs t h

/-- Who has this use in hand: whoever last began it and hasn't left it. -/
def uhold (v : U) : List (AE.Scope.Ev R U) → Option R
  | [] => none
  | .use x u :: h => if u = v then some x else uhold v h
  | .leave x u :: h => if u = v ∧ uhold v h = some x then none else uhold v h

/-- The rooms are the uses of things, and `none` is the open room. -/
def rooms (bars : U → U → Prop) : AE.Frame.Rooms R (Option (T × U)) (Rnd R T U) where
  view h k y := match k with
    | none => True
    | some (t, v) => AE.Scope.may bars (evs t h) y v
  hold h k := match k with
    | none => none
    | some (t, v) => uhold v (evs t h)

omit [DecidableEq T] in
/-- **And they fix it**: any rule for the uses of a thing that meets them is first use, use by use. -/
theorem uses_fixed (bars : U → U → Prop) (L : AE.Scope.Law R U) (c : AE.Scope.Conditions bars L)
    (h : List (Rnd R T U)) (t : T) (y : R) (v : U) :
    L (evs t h) y v ↔ (rooms bars).view h (some (t, v)) y := AE.Scope.scope_unique bars L c _ y v

end AE.Uses

/-! ## A ground for the presumption of liberty (#100)

R26 was stated, not derived (#95). Here it is traced to publicity, read for every use a robot could argue from (F9), giving way only where security requires.
Publicity unlimited, that a rule permits every robot that could argue from the thing, clashes with security as soon as two robots could (`public_all_clashes`): someone
has to give way. Read as giving way to security and nothing else, it says: whoever could argue from the thing, and whom no one else's permission excludes, may use it
(`Public`). With F9, every robot could argue from any thing at any time, and then this reading is R26 (`liberty_of_public`). Title meets it, whatever anyone could argue
from (`possession_public`). Without F9 it gives nothing: where nobody could argue from a thing, "nobody may take it up" meets it (`none_public`). So R26 is publicity
with F9, for the goods F9 covers, as far goods are (#4); for the rest it stays a premise. What is assumed is the reading of publicity: that it gives way to security
and to nothing else. -/

namespace AE.Liberty

open AE.Settled (Law possession Conditions)

variable {R : Type} [DecidableEq R]

/-- Publicity, giving way only to security: whoever could argue from the thing, and whom no one else's permission excludes, may use it. -/
def Public (L : Law R) (A : AE.Hist R → R → Prop) : Prop := ∀ h y, A h y → (∀ z, L h z → z = y) → L h y

omit [DecidableEq R] in
/-- **Unlimited publicity clashes with security** once two robots could argue from the thing. -/
theorem public_all_clashes (L : Law R) (c : Conditions L) (A : AE.Hist R → R → Prop) (a b : R) (ne : b ≠ a)
    (f9 : ∀ h y, A h y) : ¬ ∀ h y, A h y → L h y := by
  intro p
  have q := (c.use [] a (c.start a) b).1 (p _ b (f9 _ b))
  exact ne q

omit [DecidableEq R] in
/-- **With F9, publicity is the presumption of liberty.** -/
theorem liberty_of_public (L : Law R) (A : AE.Hist R → R → Prop) (f9 : ∀ h y, A h y) (p : Public L A) : Liberty L :=
  fun h y n => p h y (f9 h y) n

theorem possession_public (A : AE.Hist R → R → Prop) : Public (possession (R := R)) A :=
  fun h y _ n => possession_liberty h y n

omit [DecidableEq R] in
/-- **Without F9 it gives nothing**: where nobody could argue from the thing, "nobody may take it up" meets publicity. -/
theorem none_public : Public (fun _ _ => False : Law R) (fun _ _ => False) := fun _ _ a _ => a

end AE.Liberty

/-! ## The whole-body shove (#101)

A shove moves the whole body: it stops an act only by taking everything the body is doing. Let the aggressor's body do `n` in all, of which the act is `k`. A shove is
all or nothing, so stopping the act takes `n`, and it spills `n - k`.
* Read through F10 as #94 reads it, a shove passes the test only where the act is the whole of what the body does (`shove_clean_iff`); otherwise it spills on uses that
  are no one's wrong (`shove_spills`), and if a shove is the only force at hand, the test and enforceability conflict once more (`shove_conflict`).
* F7 offers another line: a strike prevents a dialogue, restraint only delays one. If the test counts only what prevents, restraint while the act lasts takes nothing it
  protects, and the shove passes, whatever its degree (`restraint_passes`). But so does any restraint while the act lasts, however far beyond it (`restraint_any_degree`):
  under that reading proportion binds strikes only, and the excess-force result (#5) holds for restraint no longer. What F7 keeps is the duration: restraint after the
  act still falls on a body doing nothing wrong (`restraint_after_fails`).
So F7 can't replace F10 without giving up proportion for restraint. For a shove the choice is real: F10 forbids it wherever the act is part of what the body does; F7
permits it, and every other restraint while the act lasts. -/

namespace AE.Shove

open AE.Force (defence Enforces)
open AE.Spill (spill)

/-- A shove: everything the body does, `n`, while the act lasts, and nothing after. -/
def shove (n : Nat) (ks : List Nat) : Nat := if 0 < defence ks then n else 0

theorem shove_spills (n k : Nat) (pos : 0 < k) (lt : k < n) : 0 < spill k (shove n [k]) := by
  simp [shove, defence, spill, pos]; omega

theorem shove_clean_iff (n k : Nat) (pos : 0 < k) : spill k (shove n [k]) = 0 ↔ n ≤ k := by
  simp [shove, defence, spill, pos]; omega

/-- **If a shove is all there is, the test and enforceability conflict** wherever the act is part of what the body does. -/
theorem shove_conflict (n k : Nat) (pos : 0 < k) (lt : k < n) : ¬ ∃ d, (d = 0 ∨ d = n) ∧ k ≤ d ∧ spill k d = 0 := by
  rintro ⟨d, e | e, s, c⟩ <;> subst e <;> simp [spill] at c <;> omega

inductive Force where
  | strike
  | restrain

/-- What the test protects that the force takes: under F7 restraint while the act lasts takes nothing a dialogue can't resume. -/
def harms : Force → Nat → Nat → Nat
  | .strike, k, d => spill k d
  | .restrain, k, d => if 0 < k then 0 else d

def Passes (f : Force) (g : List Nat → Nat) : Prop := ∀ ks, harms f (defence ks) (g ks) = 0

/-- **Read through F7, a shove passes**, and enforces wherever the act is part of what the body does. -/
theorem restraint_passes (n : Nat) : Passes .restrain (shove n) ∧ (∀ k, k ≤ n → defence [k] ≤ shove n [k]) := by
  refine ⟨fun ks => ?_, fun k le => ?_⟩
  · by_cases p : 0 < defence ks <;> simp [harms, shove, p]
  · by_cases p : 0 < k
    · simp [shove, defence, p]; exact le
    · simp [shove, defence, p]; omega

/-- **But so does any restraint while the act lasts, of whatever degree**: under F7, proportion binds strikes only. -/
theorem restraint_any_degree (g : List Nat → Nat) (after : ∀ ks, defence ks = 0 → g ks = 0) : Passes .restrain g := by
  intro ks
  by_cases p : 0 < defence ks
  · simp [harms, p]
  · simp [harms, p, after ks (by omega)]

/-- What F7 keeps is the duration: restraint after the act fails. -/
theorem restraint_after_fails : ¬ Passes .restrain (fun ks => ks.foldr max 0) := by
  intro h; have := h [0, 1]; simp [harms, defence] at this

end AE.Shove

/-! ## Least sufficient force (#102)

Where force can't be measured to the act (#96, #101), something has to say what spill the exemption allows. The reading adopted (R28, the author's decision of
22 December, over strict F10 and F7): force or restraint that goes beyond the act is permitted only if nothing finer would stop it, and only while the act lasts.
Each way of stopping an act is an option, with whether it stops the act and how much it spills. Permitted are the options that stop it and spill no more than any other
that does (`Least`). Where some option spills nothing, these are exactly the options that spill nothing, so where force is fine R28 is #94's proportionate defence
(`least_exact`). Where any option stops the act, some option is permitted, so the victim is never left undefended for want of fine force (`least_enforces`). In the
scenarios put to the author, of a robot A clamping B's arm and C stopping it: shoving A when the clamp could be pried off is refused (`clamp_pry`); a shove where
nothing else works passes (`clamp_shove_only`); once A has let go, nothing stops anything and nothing is permitted (`clamp_after`); and pinning A's whole body when
prying would do is refused as in the first (`clamp_pry`). With force in steps it permits the least step, as #96 found. -/

namespace AE.Least

/-- A way of stopping an act: whether it stops it, and how much falls beyond it. -/
structure Opt where
  stops : Bool
  spill : Nat

/-- **R28**: permitted is a stopping option that spills no more than any other stopping option. -/
def Least (avail : List Opt) (o : Opt) : Prop :=
  o ∈ avail ∧ o.stops = true ∧ ∀ o' ∈ avail, o'.stops = true → o.spill ≤ o'.spill

/-- **Where force is fine, R28 is proportionate defence**: if some option stops the act and spills nothing, the permitted ones are exactly those. -/
theorem least_exact (avail : List Opt) (z : Opt) (zm : z ∈ avail) (zs : z.stops = true) (z0 : z.spill = 0) (o : Opt) :
    Least avail o ↔ o ∈ avail ∧ o.stops = true ∧ o.spill = 0 := by
  constructor
  · rintro ⟨m, s, l⟩; exact ⟨m, s, by have := l z zm zs; omega⟩
  · rintro ⟨m, s, e⟩; exact ⟨m, s, fun _ _ _ => by omega⟩

/-- **The victim is never left undefended**: where some option stops the act, some option is permitted. -/
theorem least_enforces : ∀ (avail : List Opt), (∃ o ∈ avail, o.stops = true) → ∃ o, Least avail o := by
  intro avail
  induction avail with
  | nil => rintro ⟨o, m, _⟩; cases m
  | cons a l ih =>
    rintro ⟨o, m, s⟩
    by_cases hl : ∃ o ∈ l, o.stops = true
    · obtain ⟨b, ⟨bm, bs, bl⟩⟩ := ih hl
      by_cases as : a.stops = true ∧ a.spill < b.spill
      · refine ⟨a, List.mem_cons_self .., as.1, fun o' m' s' => ?_⟩
        rcases List.mem_cons.1 m' with e | m'
        · rw [e]; exact Nat.le_refl _
        · have := bl o' m' s'; omega
      · refine ⟨b, List.mem_cons_of_mem _ bm, bs, fun o' m' s' => ?_⟩
        rcases List.mem_cons.1 m' with e | m'
        · subst e; by_cases q : o'.spill < b.spill
          · exact absurd ⟨s', q⟩ as
          · omega
        · exact bl o' m' s'
    · have as : a.stops = true := by
        rcases List.mem_cons.1 m with e | m
        · rw [← e]; exact s
        · exact absurd ⟨o, m, s⟩ hl
      refine ⟨a, List.mem_cons_self .., as, fun o' m' s' => ?_⟩
      rcases List.mem_cons.1 m' with e | m'
      · rw [e]; exact Nat.le_refl _
      · exact absurd ⟨o', m', s'⟩ hl

/-- The clamp: prying takes only the act; a shove or a pin takes the whole body, `n`, of which the act is `k`. -/
def pry : Opt := ⟨true, 0⟩
def shove (n k : Nat) : Opt := ⟨true, n - k⟩

/-- **Scenarios 1 and 4**: shoving or pinning when prying would do is refused, and prying is permitted. -/
theorem clamp_pry (n k : Nat) (lt : k < n) : ¬ Least [pry, shove n k] (shove n k) ∧ Least [pry, shove n k] pry := by
  constructor
  · rintro ⟨_, _, l⟩; have := l pry (by simp) rfl; simp [pry, shove] at this; omega
  · exact ⟨by simp, rfl, fun o' _ _ => by simp [pry]⟩

/-- **Scenario 2**: where only a shove stops the act, it passes. -/
theorem clamp_shove_only (n k : Nat) : Least [shove n k] (shove n k) :=
  ⟨by simp, rfl, fun o' m _ => by simp at m; rw [m]; exact Nat.le_refl _⟩

/-- **Scenario 3**: once the act is over nothing stops anything, and nothing is permitted. -/
theorem clamp_after (n : Nat) (o : Opt) : ¬ Least [⟨false, 0⟩, ⟨false, n⟩] o := by
  rintro ⟨m, s, _⟩; simp at m; rcases m with rfl | rfl <;> simp at s

end AE.Least

/-! ## R27 against its rivals (#103)

R27 says publicity yields to security and nothing else. Its rivals let it yield to something more, and in one good what they change is who may first take up a thing
nobody holds; after that, #66's conditions give title under each.
* *Yield to need.* "The needy first, then title" meets publicity yielding to need (`need_public`), and every condition of #66 but the two that open a thing to all:
  security, settledness and idleness hold (`need_meets`), and a release reopens the thing as at the start, to the needy (`need_reopens`). It fails impartiality
  as stated, which renames robots with their facts fixed (`need_partial`), and passes it read as renaming only robots alike in need (`need_impartial_by`). So the
  dispute between R27 and need moves into impartiality: whether a rule may see who needs what.
* *Yield to equality.* Equal shares of what nobody holds fails in the pauses whatever publicity yields to (`equal_shares_cut`, #92).
* *Yield to joint owners.* If no one may take up what all own until all consent, and consent is never given, the rule is "nobody may": it meets publicity yielding to
  the owners in common (`common_public`) and fails only R26 (`none_fails`). This rival R27 alone excludes.
So of the three, one fails on its own, one turns on impartiality, and one, the world as owned in common, is excluded by R27 and nothing else. -/

namespace AE.Liberty

open AE.Settled (Law)

variable {R : Type} [DecidableEq R]

/-- Publicity yielding to security and to `Y` as well: `Y h y` excuses refusing `y`. -/
def PublicY (L : Law R) (A : AE.Hist R → R → Prop) (Y : AE.Hist R → R → Prop) : Prop :=
  ∀ h y, A h y → (∀ z, L h z → z = y) → ¬ Y h y → L h y

variable (N : R → Prop) [DecidablePred N]

/-- Title, where only the needy may take up what nobody is entitled to. -/
def tN : AE.Hist R → Option R
  | [] => none
  | g :: h => match tN h with
    | none => match g with
      | some x => if N x then some x else none
      | none => none
    | some o => if AE.holder h = some o ∧ g = none then none else some o

/-- The needy first, then title. -/
def needL : Law R := fun h y => tN N h = some y ∨ (tN N h = none ∧ N y)

theorem need_public (A : AE.Hist R → R → Prop) : PublicY (needL N) A (fun _ y => ¬ N y) := by
  intro h y _ n ny
  cases e : tN N h with
  | none => exact Or.inr ⟨e, Decidable.of_not_not ny⟩
  | some o => exact Or.inl (by rw [e, n o (Or.inl e)])

theorem need_meets :
    (∀ h x, needL N h x → ∀ y, needL N (some x :: h) y ↔ y = x) ∧
    (∀ h x, ¬ needL N h x → ∀ y, needL N (some x :: h) y ↔ needL N h y) ∧
    (∀ h, (∀ x, AE.holder h = some x → ¬ needL N h x) → ∀ y, needL N (none :: h) y ↔ needL N h y) := by
  refine ⟨fun h x p y => ?_, fun h x p y => ?_, fun h n y => ?_⟩
  · have e : tN N (some x :: h) = some x := by
      rcases p with p | ⟨p, q⟩
      · simp [tN, p]
      · simp [tN, p, q]
    simp [needL, e, eq_comm]
  · have e : tN N (some x :: h) = tN N h := by
      cases q : tN N h with
      | none => have : ¬ N x := fun k => p (Or.inr ⟨q, k⟩); simp [tN, q, this]
      | some o => simp [tN, q]
    simp [needL, e]
  · have e : tN N (none :: h) = tN N h := by
      cases q : tN N h with
      | none => simp [tN, q]
      | some o =>
        have : ¬ AE.holder h = some o := fun k => n o k (Or.inl q)
        simp [tN, q, this]
    simp [needL, e]

/-- A release reopens the thing as at the start: to the needy. -/
theorem need_reopens (h : AE.Hist R) (x : R) (o : AE.holder h = some x) (p : tN N h = some x) (y : R) :
    needL N (none :: h) y ↔ needL N [] y := by
  simp [needL, tN, p, o]

theorem need_partial (a b : R) (na : N a) (nb : ¬ N b) : ¬ AE.Rivals.ImpartialStart (needL N) := by
  intro i
  rcases AE.Rivals.all_or_none _ i with p | p
  · rcases p b with q | ⟨_, q⟩
    · simp [tN] at q
    · exact nb q
  · exact p a (Or.inr ⟨rfl, na⟩)

/-- Impartial, if renaming keeps who needs what. -/
theorem need_impartial_by (σ : R → R) (keep : ∀ y, N (σ y) ↔ N y) (y : R) : needL N [] (σ y) ↔ needL N [] y := by
  simp [needL, tN, keep]

omit [DecidableEq R] in
/-- Yielding to owners in common who never consent, "nobody may" meets publicity. -/
theorem common_public (A : AE.Hist R → R → Prop) : PublicY (fun _ _ => False : Law R) A (fun _ _ => True) :=
  fun _ _ _ _ y => (y trivial).elim

end AE.Liberty

/-! ## Least sufficient force in doubt (#104)

R28 permits beyond the act only what nothing finer would do. A defender rarely knows what would do. Let `W` be the states the facts might be in, `K` those the defender
can't rule out, and let each option stop the act in some states. Four readings of "would do":
* *actual*: it stops the act in the state the facts are in. Nobody acting can tell which that is.
* *belief*: it stops it in the state the defender believes. A defender who is wrong is permitted what fails: in the clamp, believing the clamp can be pried off when
  it can't permits prying, which leaves B clamped (`belief_fails`); and two defenders who can't rule out the same states but believe differently are permitted
  different things (`belief_unseen`), against R25.
* *known*: it stops the act in every state the defender can't rule out. What it permits always stops the act (`known_stops`), and depends only on what can be ruled
  out. Doubt costs the aggressor: unsure whether the clamp can be pried, the defender may shove, though in fact prying would have done (`doubt_costs`). That is R15's
  allocation, the aggressor's risk. But where no option is sure, nothing is permitted, though each would work in some state (`doubt_bars`).
* *possible*: it stops the act in some state the defender can't rule out. It permits something wherever anything might work (`possible_enforces`), never spills more
  than the known reading (`possible_le_known`), and where it fails the act goes on and the next option may be tried.
So R28 needs a reading of "would do". The known reading keeps R25 and R15 and fails a victim when nothing is sure; the possible reading never fails it, at the cost of
tries that don't work. -/

namespace AE.Doubt

variable {W : Type}

structure Opt (W : Type) where
  stops : W → Bool
  spill : Nat

/-- Least spill among the options that are `ok`. -/
def LeastBy (avail : List (Opt W)) (ok : Opt W → Prop) (o : Opt W) : Prop :=
  o ∈ avail ∧ ok o ∧ ∀ o' ∈ avail, ok o' → o.spill ≤ o'.spill

def known (K : List W) (o : Opt W) : Prop := ∀ w ∈ K, o.stops w = true
def possible (K : List W) (o : Opt W) : Prop := ∃ w ∈ K, o.stops w = true
def believed (b : W) (o : Opt W) : Prop := o.stops b = true

theorem leastBy_exists (ok : Opt W → Prop) : ∀ avail : List (Opt W), (∃ o ∈ avail, ok o) → ∃ o, LeastBy avail ok o := by
  classical
  intro avail
  induction avail with
  | nil => rintro ⟨o, m, _⟩; cases m
  | cons a l ih =>
    rintro ⟨o, m, s⟩
    by_cases hl : ∃ o ∈ l, ok o
    · obtain ⟨b, bm, bs, bl⟩ := ih hl
      by_cases as : ok a ∧ a.spill < b.spill
      · refine ⟨a, List.mem_cons_self .., as.1, fun o' m' s' => ?_⟩
        rcases List.mem_cons.1 m' with e | m'
        · rw [e]; exact Nat.le_refl _
        · have := bl o' m' s'; omega
      · refine ⟨b, List.mem_cons_of_mem _ bm, bs, fun o' m' s' => ?_⟩
        rcases List.mem_cons.1 m' with e | m'
        · subst e; by_cases q : o'.spill < b.spill
          · exact absurd ⟨s', q⟩ as
          · omega
        · exact bl o' m' s'
    · have as : ok a := by
        rcases List.mem_cons.1 m with e | m
        · rw [← e]; exact s
        · exact absurd ⟨o, m, s⟩ hl
      refine ⟨a, List.mem_cons_self .., as, fun o' m' s' => ?_⟩
      rcases List.mem_cons.1 m' with e | m'
      · rw [e]; exact Nat.le_refl _
      · exact absurd ⟨o', m', s'⟩ hl

/-- **What the known reading permits always stops the act.** -/
theorem known_stops (avail : List (Opt W)) (K : List W) (o : Opt W) (p : LeastBy avail (known K) o) (w : W) (m : w ∈ K) :
    o.stops w = true := p.2.1 w m

theorem possible_enforces (avail : List (Opt W)) (K : List W) (e : ∃ o ∈ avail, possible K o) : ∃ o, LeastBy avail (possible K) o :=
  leastBy_exists _ avail e

/-- **The possible reading never spills more than the known one.** -/
theorem possible_le_known (avail : List (Opt W)) (K : List W) (ne : K ≠ []) (o o' : Opt W)
    (p : LeastBy avail (possible K) o) (q : LeastBy avail (known K) o') : o.spill ≤ o'.spill := by
  obtain ⟨w, ws⟩ := List.exists_mem_of_ne_nil K ne
  exact p.2.2 o' q.1 ⟨w, ws, q.2.1 w ws⟩

/-- The clamp, where `true` is the state in which it can be pried off. -/
def pry : Opt Bool := ⟨fun w => w, 0⟩
def shove (n k : Nat) : Opt Bool := ⟨fun _ => true, n - k⟩

/-- **Doubt costs the aggressor**: unsure whether prying works, the defender may shove, though prying would have done. -/
theorem doubt_costs (n k : Nat) : LeastBy [pry, shove n k] (known [true, false]) (shove n k) ∧
    ¬ LeastBy [pry, shove n k] (known [true, false]) pry ∧ pry.stops true = true := by
  refine ⟨⟨by simp, fun w _ => rfl, fun o' m s => ?_⟩, fun ⟨_, s, _⟩ => ?_, rfl⟩
  · simp at m; rcases m with rfl | rfl
    · have := s false (by simp); simp [pry] at this
    · exact Nat.le_refl _
  · have := s false (by simp); simp [pry] at this

/-- **A wrong belief permits what fails.** -/
theorem belief_fails (n k : Nat) : LeastBy [pry, shove n k] (believed true) pry ∧ pry.stops false = false :=
  ⟨⟨by simp, rfl, fun _ _ _ => Nat.zero_le _⟩, rfl⟩

/-- **Belief is unseen**: the same doubt, different beliefs, different permissions. -/
theorem belief_unseen (n k : Nat) :
    LeastBy [pry, shove n k] (believed true) pry ∧ ¬ LeastBy [pry, shove n k] (believed false) pry := by
  refine ⟨(belief_fails n k).1, fun ⟨_, s, _⟩ => ?_⟩
  simp [believed, pry] at s

/-- Two ways of prying, each working in one state. -/
def pryA : Opt Bool := ⟨fun w => w, 0⟩
def pryB : Opt Bool := ⟨fun w => !w, 0⟩

/-- **Where nothing is sure, the known reading permits nothing**, though something would work in every state. -/
theorem doubt_bars (o : Opt Bool) : ¬ LeastBy [pryA, pryB] (known [true, false]) o ∧ ∀ w, pryA.stops w = true ∨ pryB.stops w = true := by
  refine ⟨fun ⟨m, s, _⟩ => ?_, fun w => by cases w <;> simp [pryA, pryB]⟩
  simp at m; rcases m with rfl | rfl
  · have := s false (by simp); simp [pryA] at this
  · have := s true (by simp); simp [pryB] at this

end AE.Doubt

/-! ## R28 adopted in its mixed reading (#105)

#104 left R28 a choice of what "would do" means in doubt. The reading adopted (the author's decision of 22 December): where some option is known to stop the act, the
least of those known to; where none is, the least of those that might (`Mixed`). It turns only on what can be ruled out, so it keeps R25. Where something is sure, what
it permits always stops the act and the cost of doubt falls on the aggressor, as R15 has it (`mixed_sure`); and wherever anything might work it permits something
(`mixed_enforces`), so no victim is left undefended for want of certainty. In the clamp, unsure whether prying works, it permits the shove (`mixed_clamp`); with two prys,
each working in one state and neither sure, it permits a pry (`mixed_two_prys`). The price is named: none of the readings that turn only on what can be told can both
always stop the act and refuse the shove wherever prying would in fact do (`no_observer_rule`), since the two states look alike. -/

namespace AE.Doubt

variable {W : Type}

/-- **R28, mixed**: the least known to suffice where something is known to, otherwise the least that might. -/
def Mixed (avail : List (Opt W)) (K : List W) (o : Opt W) : Prop :=
  ((∃ o' ∈ avail, known K o') ∧ LeastBy avail (known K) o) ∨ ((¬ ∃ o' ∈ avail, known K o') ∧ LeastBy avail (possible K) o)

theorem mixed_sure (avail : List (Opt W)) (K : List W) (e : ∃ o' ∈ avail, known K o') (o : Opt W) (p : Mixed avail K o) (w : W) (m : w ∈ K) :
    o.stops w = true := by
  rcases p with ⟨_, p⟩ | ⟨n, _⟩
  · exact p.2.1 w m
  · exact absurd e n

theorem mixed_enforces (avail : List (Opt W)) (K : List W) (e : ∃ o ∈ avail, possible K o) : ∃ o, Mixed avail K o := by
  by_cases k : ∃ o' ∈ avail, known K o'
  · obtain ⟨o, p⟩ := leastBy_exists _ avail k; exact ⟨o, Or.inl ⟨k, p⟩⟩
  · obtain ⟨o, p⟩ := leastBy_exists _ avail e; exact ⟨o, Or.inr ⟨k, p⟩⟩

theorem mixed_clamp (n k : Nat) : Mixed [pry, shove n k] [true, false] (shove n k) := by
  have e : ∃ o' ∈ [pry, shove n k], known [true, false] o' := ⟨shove n k, by simp, fun _ _ => rfl⟩
  exact Or.inl ⟨e, (doubt_costs n k).1⟩

theorem mixed_two_prys : Mixed [pryA, pryB] [true, false] pryA := by
  have n : ¬ ∃ o' ∈ [pryA, pryB], known [true, false] o' := fun ⟨o, m, s⟩ => (doubt_bars o).1 ⟨m, s, fun o' m' s' => by
    simp at m m'; rcases m with rfl | rfl <;> rcases m' with rfl | rfl <;> simp [pryA, pryB]⟩
  exact Or.inr ⟨n, by simp, ⟨true, by simp, rfl⟩, fun o' _ _ => Nat.zero_le _⟩

/-- **No rule that sees only what can be told does both**: always stop the act, and refuse the shove wherever prying would in fact do. -/
theorem no_observer_rule (n k : Nat) :
    ¬ ∃ o ∈ [pry, shove n k], (∀ w ∈ [true, false], o.stops w = true) ∧ (∀ w ∈ [true, false], pry.stops w = true → o = pry) := by
  rintro ⟨o, m, s, q⟩
  have e := q true (by simp) rfl
  subst e
  have := s false (by simp); simp [pry] at this

end AE.Doubt

/-! ## A recall moves permission, not the thing (#106)

The review of 22 December found that `hold` counted a recall (`fetch x`) as `x` taking the thing in hand, whether or not the recall was valid. A robot whose recall
failed then had in hand a room it may not use, and its body was open to force (`m_enforce`). Now a recall moves no one's hold: physical taking is a use, and a recall
changes only who may use the thing. A recall that fails changes nothing at all (`fetch_failed`), so it can't make anyone a wrongdoer (`fetch_wrongs_no_one`). A recall
that succeeds ends the guest's permission and leaves the thing where it is: a guest that keeps it then has in hand what it may not use, as at the end of any loan
(`recall_ends_leave`), and may be stopped. -/

namespace AE.Merged

variable {R K : Type} [DecidableEq R] [DecidableEq K]

theorem fetch_failed (x : R) (h : List (AE.Combined.Ev R)) (o : (AE.Combined.st h).owners ≠ [x]) :
    AE.Combined.st (.fetch x :: h) = AE.Combined.st h ∧ hold (.fetch x :: h) = hold h := by
  simp [AE.Combined.st, AE.Combined.step, o, hold]

/-- **A failed recall wrongs no one**: everyone who has a room in hand without leave did so before. -/
theorem fetch_wrongs_no_one (k0 : K) (h : List (Rnd R K)) (g : Rnd R K) (k : K) (x : R) (e : g (.good k) = some (.fetch x))
    (o : (AE.Combined.st (evs (.good k) h)).owners ≠ [x]) (others : ∀ j, j ≠ .good k → g j = none) (y : R) :
    Wrong k0 (g :: h) y ↔ Wrong k0 h y := by
  have same : ∀ j : K, evs (.good j) (g :: h) = if j = k then .fetch x :: evs (.good k) h else evs (.good j) h := by
    intro j
    by_cases jk : j = k
    · subst jk; simp [evs, e]
    · have : g (.good j) = none := others _ (by simp [jk])
      simp [evs, this, jk]
  have f := fetch_failed x _ o
  unfold Wrong
  constructor <;> rintro ⟨j, ne, c, n⟩ <;> refine ⟨j, ne, ?_, ?_⟩
  all_goals by_cases jk : j = k
  all_goals simp only [same, jk, ite_true, ite_false] at c n ⊢
  all_goals first
    | (subst jk; simp only [AE.Combined.may, f.1, f.2] at c n ⊢; exact c)
    | (subst jk; simp only [AE.Combined.may, f.1, f.2] at c n ⊢; exact n)
    | exact c
    | exact n

/-- **A valid recall ends the guest's leave**, and leaves the thing where it is. -/
theorem recall_ends_leave (x z : R) (ne : z ≠ x) (h : List (AE.Combined.Ev R)) (o : (AE.Combined.st h).owners = [x]) (c : hold h = some z) :
    hold (.fetch x :: h) = some z ∧ ¬ AE.Combined.may (.fetch x :: h) z := by
  refine ⟨by simp [hold, c], fun p => ne ((AE.Combined.c_fetch h x o z).1 p)⟩

end AE.Merged

/-! ## F10 with interests that overlap (#107)

`spill k d := d - k` measures force on one scale. Here a force takes a set of interests, `hit`; the act engages some of the body's interests, `act`; and the robot's
dialogue uses some, `own`. Two readings of what the test protects: all that the dialogue uses (`Strict`), or all of it but what the act engages (`Except`).
* Where act and dialogue share nothing the readings agree (`disjoint_agree`) and force confined to the act passes (`disjoint_stops`). That is F10's case.
* Where they share something that must be taken to stop the act, no force that stops it passes the strict reading (`overlap_conflict`). And a robot argues with its body (F1):
  if that means the whole of it, act and dialogue always overlap (`whole_body`). So F10 as a fact isn't enough: defence also needs the second reading, that what an
  aggression engages isn't protected though a dialogue uses it too. That is normative, and is now named (R29).
* With it, for a whole body, the test passes exactly the force that takes nothing but what the act engages (`except_exact`): proportion as inclusion, with no scale.
* The duration needs neither the scale nor disjointness: once the act is over, force on anything the dialogue uses fails under both readings (`late_refuted`), and force on
  what it doesn't use passes both (`late_idle`), so what is ruled out late depends on how much of the body a dialogue uses. That takes R29 in the
  present tense. Read as "what an aggression has ever engaged isn't protected", it passes late force on the same interests (`lasting_rival`), which is R7′ again; so for a
  whole body it is R29's tense, not F10, that ends the exemption with the act.
* Subtraction is right when force takes units one by one, the act's first (`subtraction`); taken in another order the smallest force already spills (`order_matters`).
* Without a scale "least" can fail to exist: of two ways to stop an act that spill on different things neither spills less (`no_least`), and R28 can ask only that nothing
  strictly less would do, which permits both (`both_minimal`). -/

namespace AE.Interests

variable {I : Type}

def Strict (own hit : I → Prop) : Prop := ∀ i, hit i → ¬ own i
def Except (act own hit : I → Prop) : Prop := ∀ i, hit i → own i → act i

theorem disjoint_agree (act own hit : I → Prop) (d : ∀ i, act i → ¬ own i) : Strict own hit ↔ Except act own hit :=
  ⟨fun s i h o => absurd o (s i h), fun e i h o => d i (e i h o) o⟩

theorem disjoint_stops (act own : I → Prop) (d : ∀ i, act i → ¬ own i) : Strict own act := d

/-- **Overlap brings the conflict back**: if stopping the act means taking something the dialogue uses, no force that stops it passes. -/
theorem overlap_conflict (own need : I → Prop) (i : I) (n : need i) (o : own i) : ¬ ∃ hit : I → Prop, (∀ j, need j → hit j) ∧ Strict own hit :=
  fun ⟨_, s, p⟩ => p i (s i n) o

/-- **If a robot argues with its whole body, act and dialogue always overlap.** -/
theorem whole_body (act : I → Prop) (i : I) (a : act i) : ¬ ∃ hit : I → Prop, (∀ j, act j → hit j) ∧ Strict (fun _ => True) hit :=
  overlap_conflict _ act i a trivial

/-- **With R29 proportion is inclusion**: force passes exactly when it takes nothing but what the act engages. -/
theorem except_exact (act hit : I → Prop) : Except act (fun _ => True) hit ↔ ∀ i, hit i → act i :=
  ⟨fun e i h => e i h trivial, fun e i h _ => e i h⟩

/-- **Late force fails on either reading** where it takes anything the dialogue uses. -/
theorem late_refuted (own hit : I → Prop) (i : I) (h : hit i) (o : own i) : ¬ Strict own hit ∧ ¬ Except (fun _ => False) own hit :=
  ⟨fun s => s i h o, fun e => e i h o⟩

/-- **R29 without its tense is the lasting exemption**: if what a past act engaged stays unprotected, late force on it passes. -/
theorem lasting_rival (past : I → Prop) (i : I) (a : past i) : Except past (fun _ => True) past ∧ ¬ Except (fun _ => False) (fun _ => True) past :=
  ⟨fun _ h _ => h, fun e => e i a trivial⟩

theorem late_idle (own hit : I → Prop) (n : ∀ i, hit i → ¬ own i) : Strict own hit ∧ Except (fun _ => False) own hit :=
  ⟨n, fun i h o => n i h o⟩

/-- **What makes spill a subtraction**: units taken one by one, the act's first. -/
theorem subtraction (act rest : List I) (d : Nat) : (act ++ rest).take d = act.take d ++ rest.take (AE.Spill.spill act.length d) := by
  simp [AE.Spill.spill, List.take_append]

/-- In another order the smallest force already takes what isn't the act. -/
theorem order_matters (act rest : List I) (r : I) : (r :: rest ++ act).take 1 = [r] := by simp

def Sub (a b : I → Prop) : Prop := ∀ i, a i → b i

/-- **Without a scale there may be no least**: two ways to stop an act, spilling on different things. -/
theorem no_least : ¬ Sub (fun b : Bool => b = true) (fun b => b = false) ∧ ¬ Sub (fun b : Bool => b = false) (fun b => b = true) :=
  ⟨fun s => by simpa using s true rfl, fun s => by simpa using s false rfl⟩

/-- `s` is among the spills `A`, and nothing in `A` is strictly less. -/
def Minimal (A : List (I → Prop)) (s : I → Prop) : Prop := s ∈ A ∧ ∀ t ∈ A, Sub t s → Sub s t

theorem both_minimal : ∀ s ∈ [(fun b : Bool => b = true), (fun b => b = false)], Minimal [(fun b : Bool => b = true), (fun b => b = false)] s := by
  intro s m
  refine ⟨m, fun t n u => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m n
  rcases m with rfl | rfl <;> rcases n with rfl | rfl
  · exact u
  · exact absurd u no_least.2
  · exact absurd u no_least.1
  · exact u

end AE.Interests

/-! ## Each owner's consent, recorded (#108)

`join xs y` (#99) said that `xs` together admit `y`, and compared `xs` with the owners as a list: the same owners named in another order admitted no one, and nothing recorded
that each had agreed. Now the order doesn't matter (`join_order`), and a layer above the rule records approvals one by one. An owner agrees to a partner or takes that back; the
partner is admitted at the approval that completes the set. The layer writes the `join` itself, naming the owners there are, so every result about the rule holds of what it writes.
* An approval counts only from an owner and lapses when its maker stops being one (`by_owners`), and each that counts was given and not taken back since (`recorded`).
* A partner admitted this way has the approval of every owner (`admitted_by_all`), and when every owner has approved it is admitted (`all_admit`).
* One owner's silence is enough to keep a newcomer out (`one_blocks`), and approvals are used up when they admit, so a partner that leaves isn't let back in on old ones (`used_up`).
Not modelled: the newcomer's own acceptance, a convention as for gifts (it may give the share up at once), and approval with conditions. -/

namespace AE.Consent

open AE.Combined (st step)

variable {R : Type} [DecidableEq R]

omit [DecidableEq R] in
theorem perm_ne {a b : List R} (p : a.Perm b) : a ≠ [] ↔ b ≠ [] := by
  constructor
  · rintro n rfl; exact n p.eq_nil
  · rintro n rfl; exact n p.symm.eq_nil

/-- **The order in which the owners are named doesn't matter.** -/
theorem join_order (h : List (AE.Combined.Ev R)) (xs ys : List R) (y : R) (p : xs.Perm ys) : st (.join xs y :: h) = st (.join ys y :: h) := by
  have a : (st h).owners.Perm xs ↔ (st h).owners.Perm ys := ⟨fun q => q.trans p, fun q => q.trans p.symm⟩
  simp only [st, step, a, perm_ne p, p.mem_iff]

inductive Act (R : Type) where
  | ev (e : AE.Combined.Ev R)
  | agree (x y : R)
  | retract (x y : R)

def isJoin : AE.Combined.Ev R → Bool
  | .join _ _ => true
  | _ => false

/-- Every owner's approval of `y` is in `A`, and the thing can take a partner. -/
def Ready (h : List (AE.Combined.Ev R)) (A : List (R × R)) (y : R) : Prop :=
  (∀ o ∈ (st h).owners, (o, y) ∈ A) ∧ y ∉ (st h).owners ∧ (st h).guest = none

instance (h : List (AE.Combined.Ev R)) (A : List (R × R)) (y : R) : Decidable (Ready h A y) := by unfold Ready; infer_instance

/-- What the rule's own history is, and the approvals that stand. A bare `join` isn't an act here: only approvals admit. -/
def run : List (Act R) → List (AE.Combined.Ev R) × List (R × R)
  | [] => ([], [])
  | .ev e :: h => if isJoin e then run h else (e :: (run h).1, (run h).2.filter fun p => p.1 ∈ (st (e :: (run h).1)).owners)
  | .agree x y :: h =>
    if x ∈ (st (run h).1).owners then
      if Ready (run h).1 ((x, y) :: (run h).2) y then (.join (st (run h).1).owners y :: (run h).1, (run h).2.filter fun p => p.2 ≠ y)
      else ((run h).1, (x, y) :: (run h).2)
    else run h
  | .retract x y :: h => ((run h).1, (run h).2.filter fun p => p ≠ (x, y))

def owners (h : List (Act R)) : List R := (st (run h).1).owners

theorem join_adds (h : List (AE.Combined.Ev R)) (y : R) (ne : (st h).owners ≠ []) (n : y ∉ (st h).owners) (g : (st h).guest = none) :
    (st (.join (st h).owners y :: h)).owners = (st h).owners ++ [y] := by
  simp [st, step, ne, n, g]

/-- **Only owners' approvals stand.** -/
theorem by_owners : ∀ (h : List (Act R)) p, p ∈ (run h).2 → p.1 ∈ owners h := by
  intro h
  induction h with
  | nil => intro p m; cases m
  | cons e h ih =>
    intro p
    unfold owners at *
    cases e with
    | ev e =>
      simp only [run]; split
      · exact ih p
      · intro m; simpa using (List.mem_filter.1 m).2
    | agree x y =>
      simp only [run]; split
      · next o =>
        split
        · next r =>
          intro m
          rw [join_adds _ _ (List.ne_nil_of_mem o) r.2.1 r.2.2]
          exact List.mem_append_left _ (ih p (List.mem_filter.1 m).1)
        · intro m
          rcases List.mem_cons.1 m with rfl | m
          · exact o
          · exact ih p m
      · exact ih p
    | retract x y => intro m; exact ih p (List.mem_filter.1 m).1

/-- **Every approval that stands was given, and not taken back since.** -/
theorem recorded (x y : R) : ∀ h : List (Act R), (x, y) ∈ (run h).2 → ∃ l h', h = l ++ .agree x y :: h' ∧ Act.retract x y ∉ l := by
  intro h
  induction h with
  | nil => intro m; cases m
  | cons e h ih =>
    have up : (x, y) ∈ (run h).2 → e ≠ .retract x y → ∃ l h', e :: h = l ++ .agree x y :: h' ∧ Act.retract x y ∉ l := by
      intro m n
      obtain ⟨l, h', q, r⟩ := ih m
      exact ⟨e :: l, h', by rw [q]; rfl, fun k => (List.mem_cons.1 k).elim (fun k => n k.symm) r⟩
    cases e with
    | ev e =>
      simp only [run]; split
      · intro m; exact up m (by simp)
      · intro m; exact up (List.mem_filter.1 m).1 (by simp)
    | agree a b =>
      simp only [run]; split
      · split
        · intro m; exact up (List.mem_filter.1 m).1 (by simp)
        · intro m
          rcases List.mem_cons.1 m with q | m
          · cases q; exact ⟨[], h, rfl, by simp⟩
          · exact up m (by simp)
      · intro m; exact up m (by simp)
    | retract a b =>
      intro m
      have k := List.mem_filter.1 m
      exact up k.1 (by rintro q; cases q; simp at k)

/-- **A partner admitted has every owner's approval**: the one who completes it, and each other's, standing. -/
theorem admitted_by_all (h : List (Act R)) (x y z : R) (n : z ∉ owners h) (m : z ∈ owners (.agree x y :: h)) :
    z = y ∧ x ∈ owners h ∧ ∀ o ∈ owners h, o = x ∨ (o, y) ∈ (run h).2 := by
  unfold owners at *
  simp only [run] at m
  split at m
  · next o =>
    split at m
    · next r =>
      rw [join_adds _ _ (List.ne_nil_of_mem o) r.2.1 r.2.2] at m
      rcases List.mem_append.1 m with m | m
      · exact absurd m n
      · refine ⟨List.mem_singleton.1 m, o, fun w k => ?_⟩
        rcases List.mem_cons.1 (r.1 w k) with q | q
        · exact Or.inl (congrArg Prod.fst q)
        · exact Or.inr q
    · exact absurd m n
  · exact absurd m n

/-- **When every owner has approved, the partner is in.** -/
theorem all_admit (h : List (Act R)) (x y : R) (o : x ∈ owners h) (n : y ∉ owners h) (g : (st (run h).1).guest = none)
    (a : ∀ w ∈ owners h, w ≠ x → (w, y) ∈ (run h).2) : owners (.agree x y :: h) = owners h ++ [y] := by
  unfold owners at *
  have r : Ready (run h).1 ((x, y) :: (run h).2) y := ⟨fun w k => by
    by_cases e : w = x
    · subst e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (a w k e), n, g⟩
  simp only [run, o, r, ite_true]
  exact join_adds _ _ (List.ne_nil_of_mem o) n g

/-- **One owner's silence keeps a newcomer out.** -/
theorem one_blocks (h : List (Act R)) (x y w : R) (k : w ∈ owners h) (wx : w ≠ x) (s : (w, y) ∉ (run h).2) : (run (.agree x y :: h)).1 = (run h).1 := by
  have r : ¬ Ready (run h).1 ((x, y) :: (run h).2) y := fun r => by
    rcases List.mem_cons.1 (r.1 w k) with q | q
    · exact wx (congrArg Prod.fst q)
    · exact s q
  simp only [run, r, ite_false]; split <;> rfl

/-- **Approvals are used up when they admit.** -/
theorem used_up (h : List (Act R)) (x y : R) (n : y ∉ owners h) (m : y ∈ owners (.agree x y :: h)) (w : R) : (w, y) ∉ (run (.agree x y :: h)).2 := by
  unfold owners at *
  simp only [run] at m ⊢
  split at m
  · next o =>
    split at m
    · next r => simp only [o, r, ite_true]; intro k; simpa using (List.mem_filter.1 k).2
    · exact absurd m n
  · exact absurd m n

end AE.Consent

/-! ## A ground for R27, and two more rivals (#109)

R27 says publicity yields to security and to nothing else, and #100 gets the presumption of liberty from it almost by restating it. Here is a ground that doesn't name security. Call a
prohibition *idle* if lifting it breaks none of the rule's other conditions. A rule with no idle prohibition is `Tight`: nothing more could be permitted with the rest kept.
* "Nobody may take up what nobody has used" is idle through and through: title permits more and meets the same conditions (`none_slack`). Title is tight (`title_tight`), and so is every
  lottery (`lottery_tight`), so tightness excludes just what R27 was needed for; impartiality excludes the lotteries. Together they give the open start (`tight_start`), without F9.
* It is still a premise (R30), and relative to the conditions: whoever holds that the world is owned in common adds a condition, and then the prohibition isn't idle.

*A publicly agreed lottery.* If the robots of a set `P` agree that only the drawn one takes the thing up, the rule refuses only the signers that weren't drawn (`agreed_refuses`). An outsider may
take it and then has title against them all (`agreed_outsider`), and if everyone signed, the drawn one alone may start (`agreed_all`). So it is a waiver among signers, not a rival for those who
never signed.

*Common access with a congestion rule.* A thing that holds `k` users admits a newcomer while there is a place. It refuses only when full (`cong_full`), never holds more than `k` (`cong_bound`),
and secures each user's place until it leaves (`cong_secure`). So it meets R27. With one place it is one user at a time (`cong_one`), and if "leave" is read as letting go it is title to a place. But title to
the whole of a thing that holds two refuses a newcomer while there is a place (`whole_refuses`). So R27 grants title as far as one use shuts out another, and no further: to a place, not to the hall. -/

namespace AE.Idle

open AE.Settled (Law possession Conditions)

variable {R : Type} [DecidableEq R]

/-- The conditions of #66 without the open start. -/
structure Rest (L : Law R) : Prop where
  use : ∀ h x, L h x → ∀ y, L (some x :: h) y ↔ y = x
  settled : ∀ h x, ¬ L h x → ∀ y, L (some x :: h) y ↔ L h y
  release : ∀ h x, AE.holder h = some x → L h x → ∀ y, L (none :: h) y
  idle : ∀ h, (∀ x, AE.holder h = some x → ¬ L h x) → ∀ y, L (none :: h) y ↔ L h y

/-- Nothing more can be permitted with the rest kept. -/
def Tight (L : Law R) : Prop := Rest L ∧ ∀ M : Law R, Rest M → (∀ h y, L h y → M h y) → ∀ h y, M h y → L h y

theorem title_rest : Rest (possession (R := R)) :=
  have c := AE.Settled.possession_settled (R := R)
  ⟨c.use, c.settled, c.release, c.idle⟩

omit [DecidableEq R] in
/-- Rules that meet the rest and agree at the start agree always. -/
theorem same_start (L M : Law R) (l : Rest L) (m : Rest M) (s : ∀ y, L [] y ↔ M [] y) : ∀ h y, L h y ↔ M h y := by
  intro h
  induction h with
  | nil => exact s
  | cons g h ih =>
    intro y
    cases g with
    | some x =>
      by_cases p : L h x
      · rw [l.use h x p y, m.use h x ((ih x).1 p) y]
      · rw [l.settled h x p y, m.settled h x (fun q => p ((ih x).2 q)) y, ih y]
    | none =>
      by_cases p : ∃ x, AE.holder h = some x ∧ L h x
      · obtain ⟨x, e, p⟩ := p
        exact ⟨fun _ => m.release h x e ((ih x).1 p) y, fun _ => l.release h x e p y⟩
      · rw [l.idle h (fun x e q => p ⟨x, e, q⟩) y, m.idle h (fun x e q => p ⟨x, e, (ih x).2 q⟩) y, ih y]

/-- **Title has no idle prohibition.** -/
theorem title_tight : Tight (possession (R := R)) :=
  ⟨title_rest, fun M m le h y q => (same_start M possession m title_rest (fun _ => ⟨fun _ => Or.inr rfl, le [] _⟩) h y).1 q⟩

theorem lottery_tight (a : R) : Tight (AE.Rivals.lottery a) := by
  have c := AE.Rivals.lottery_meets a
  have l : Rest (AE.Rivals.lottery a) := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩
  refine ⟨l, fun M m le h y q => (same_start M _ m l (fun z => ⟨fun p => ?_, le [] z⟩) h y).1 q⟩
  by_cases e : z = a
  · subst e; exact Or.inl rfl
  · have n := AE.Rivals.lottery_fails_start a z e
    have k : AE.Rivals.lottery a [some z] a := (l.settled [] z n a).2 (Or.inl rfl)
    exact absurd ((m.use [] z p a).1 (le _ _ k)).symm e

/-- **"Nobody may" is idle**: title permits more and meets the same conditions. -/
theorem none_slack (y : R) : ¬ Tight (fun _ _ => False : Law R) :=
  fun t => t.2 possession title_rest (fun _ _ p => p.elim) [] y (Or.inr rfl)

/-- **No idle prohibition, and impartiality, give the open start.** -/
theorem tight_start (L : Law R) (t : Tight L) (i : AE.Rivals.ImpartialStart L) : ∀ y, L [] y := by
  rcases AE.Rivals.all_or_none L i with p | p
  · exact p
  · intro y
    have n : ∀ h z, ¬ L h z := by
      intro h
      induction h with
      | nil => exact p
      | cons g h ih =>
        intro z
        cases g with
        | some x => rw [t.1.settled h x (ih x) z]; exact ih z
        | none => rw [t.1.idle h (fun x _ => ih x) z]; exact ih z
    exact absurd (t.2 possession title_rest (fun h z q => absurd q (n h z)) [] y (Or.inr rfl)) (p y)

/-- **So title is the only tight and impartial rule.** -/
theorem tight_unique (L : Law R) (t : Tight L) (i : AE.Rivals.ImpartialStart L) : ∀ h y, L h y ↔ possession h y :=
  AE.Settled.settled_unique L ⟨tight_start L t i, t.1.use, t.1.settled, t.1.release, t.1.idle⟩

/-! ### A publicly agreed lottery -/

/-- Who may start when the robots of `P` agreed that among them only `d` does. -/
def free (P : R → Prop) (d : R) : R → Prop := fun y => ¬ P y ∨ y = d

variable (P : R → Prop) [DecidablePred P] (d : R)

instance : DecidablePred (free P d) := fun y => by unfold free; infer_instance

def agreed : Law R := AE.Liberty.needL (free P d)

/-- It refuses only signers that weren't drawn, or whom another's use excludes. -/
theorem agreed_refuses (A : AE.Hist R → R → Prop) : AE.Liberty.PublicY (agreed P d) A (fun _ y => P y ∧ y ≠ d) := by
  intro h y a n ny
  refine AE.Liberty.need_public (free P d) A h y a n fun k => ny ?_
  exact ⟨Decidable.of_not_not fun q => k (Or.inl q), fun q => k (Or.inr q)⟩

/-- **It binds no one that didn't sign**: an outsider may take the thing up, and is then its only user. -/
theorem agreed_outsider (z : R) (o : ¬ P z) : agreed P d [] z ∧ ∀ y, agreed P d [some z] y ↔ y = z :=
  have p : agreed P d [] z := Or.inr ⟨rfl, Or.inl o⟩
  ⟨p, (AE.Liberty.need_meets (free P d)).1 [] z p⟩

theorem agreed_all (all : ∀ y, P y) (y : R) : agreed P d [] y ↔ y = d := by
  simp [agreed, AE.Liberty.needL, AE.Liberty.tN, free, all]

/-! ### Common access with a congestion rule -/

inductive Ev (R : Type) where
  | use (x : R)
  | leave (x : R)

/-- Who is using a thing that holds `k`. -/
def inside (k : Nat) : List (Ev R) → List R
  | [] => []
  | .use x :: h => if x ∈ inside k h then inside k h else if (inside k h).length < k then x :: inside k h else inside k h
  | .leave x :: h => (inside k h).filter fun z => z ≠ x

def cong (k : Nat) (h : List (Ev R)) (y : R) : Prop := y ∈ inside k h ∨ (inside k h).length < k

/-- **It refuses only when the thing is full.** -/
theorem cong_full (k : Nat) (h : List (Ev R)) (y : R) (n : ¬ cong k h y) : k ≤ (inside k h).length :=
  Nat.le_of_not_lt fun l => n (Or.inr l)

theorem cong_bound (k : Nat) : ∀ h : List (Ev R), (inside k h).length ≤ k := by
  intro h
  induction h with
  | nil => exact Nat.zero_le _
  | cons e h ih =>
    cases e with
    | use x =>
      simp only [inside]; split
      · exact ih
      · split
        · next l => exact l
        · exact ih
    | leave x => exact Nat.le_trans (List.length_filter_le _ _) ih

/-- **A user's place is its own until it leaves.** -/
theorem cong_secure (k : Nat) (h : List (Ev R)) (x : R) (m : x ∈ inside k h) : ∀ l : List (Ev R), Ev.leave x ∉ l → cong k (l ++ h) x := by
  intro l n
  refine Or.inl ?_
  induction l with
  | nil => exact m
  | cons e l ih =>
    have i := ih fun q => n (List.mem_cons_of_mem _ q)
    cases e with
    | use z =>
      simp only [List.cons_append, inside]; split
      · exact i
      · split
        · exact List.mem_cons_of_mem _ i
        · exact i
    | leave z =>
      have zx : x ≠ z := fun q => n (q ▸ List.mem_cons_self ..)
      simp only [List.cons_append, inside]
      exact List.mem_filter.2 ⟨i, by simpa using zx⟩

/-- With one place: one user at a time, and open once it leaves. -/
theorem cong_one (x y : R) : (cong 1 [Ev.use x] y ↔ y = x) ∧ cong 1 [.leave x, .use x] y := by
  simp [cong, inside]

/-- Title to the whole thing: its first user alone, until it leaves. -/
def first : List (Ev R) → Option R
  | [] => none
  | .use x :: h => match first h with
    | none => some x
    | some o => some o
  | .leave x :: h => if first h = some x then none else first h

def whole (h : List (Ev R)) (y : R) : Prop := first h = none ∨ first h = some y

/-- **Title to the whole of a thing that holds two shuts out a newcomer while there is a place.** -/
theorem whole_refuses (k : Nat) (two : 2 ≤ k) (x y : R) (ne : y ≠ x) :
    ¬ whole [Ev.use x] y ∧ (inside k [Ev.use x]).length < k ∧ cong k [Ev.use x] y := by
  have l : (inside k [Ev.use x]).length < k := by
    have : 0 < k := by omega
    simp [inside, this]; omega
  exact ⟨by simp [whole, first, ne.symm], l, Or.inr l⟩

end AE.Idle

/-! ## Impartiality and need (#110)

"The needy first" (#103) fails impartiality only if a rule may not see who needs what. Three kinds of need, and what excludes each.
* *Need others can't tell.* The rule then permits differently in two cases that nobody can tell apart (`need_unseen`), against R25.
* *Need as declared.* A robot declares it at no cost, and once all have, the rule is title (`declare_all`).
* *Need others can tell.* Where nobody is in need the rule forbids the thing to everyone, so as stated it fails the presumption of liberty (`no_needy`); repaired, so that then all may
  start (`repaired_open`), it passes all but one thing: that a rule not look at circumstances. That is now a reading (R31): what a justified rule permits a robot turns on what robots have
  done, not on what they are or lack. `Blind` says it, and it turns impartiality between robots alike in need into impartiality between all (`blind_impartial`).
So R31 carries only visible need. It is what #66's form assumes, since a verdict there is a function of the acts. -/

namespace AE.Need

open AE.Settled (Law possession)
open AE.Liberty (needL tN Liberty)

variable {R : Type} [DecidableEq R]

/-- A rule given the facts of who is in need: it is blind if they change nothing. -/
def Blind (F : (R → Prop) → Law R) : Prop := ∀ N M h y, F N h y ↔ F M h y

/-- **Need that can't be told breaks R25**: the same acts, and a different verdict. -/
theorem need_unseen (a : R) : needL (fun y => y = a) [] a ∧ ¬ needL (fun _ : R => False) [] a := by
  simp [needL, tN]

theorem tN_all : ∀ h : AE.Hist R, tN (fun _ => True) h = AE.r h := by
  intro h
  induction h with
  | nil => rfl
  | cons g h ih =>
    cases e : AE.r h with
    | none => cases g <;> simp [tN, AE.r, ih, e]
    | some o =>
      cases g with
      | none => by_cases q : AE.holder h = some o <;> simp [tN, AE.r, ih, e, q]
      | some x => by_cases q : x = o <;> simp [tN, AE.r, ih, e, q]

/-- **If all declare themselves in need, "the needy first" is title.** -/
theorem declare_all (h : AE.Hist R) (y : R) : needL (fun _ => True) h y ↔ possession h y := by
  simp [needL, possession, tN_all]

/-- **Where nobody is in need nobody may take the thing up**, against the presumption of liberty. -/
theorem no_needy (y : R) : (∀ z : R, ¬ needL (fun _ => False) [] z) ∧ ¬ Liberty (needL (fun _ : R => False)) := by
  have n : ∀ z : R, ¬ needL (fun _ => False) [] z := by simp [needL, tN]
  exact ⟨n, fun l => n y (l [] y fun z p => absurd p (n z))⟩

/-- Repaired: the needy first while there are any. -/
theorem repaired_open (N : R → Prop) [DecidablePred N] [Decidable (∀ z, ¬ N z)] :
    ((∀ z, ¬ N z) → ∀ y, needL (fun y => N y ∨ ∀ z, ¬ N z) [] y) ∧ ((∃ z, N z) → ∀ y, needL (fun y => N y ∨ ∀ z, ¬ N z) [] y ↔ N y) := by
  constructor
  · intro n y; exact Or.inr ⟨rfl, Or.inr n⟩
  · rintro ⟨z, p⟩ y
    have : ¬ ∀ z, ¬ N z := fun n => n z p
    simp only [needL, tN, this, or_false, true_and]
    constructor
    · rintro (q | q)
      · cases q
      · exact q
    · exact Or.inr

omit [DecidableEq R] in
/-- **Blind to need, impartial between the like is impartial between all.** -/
theorem blind_impartial (F : (R → Prop) → Law R) (b : Blind F)
    (i : ∀ N (σ : R → R), Function.Injective σ → (∀ y, N (σ y) ↔ N y) → ∀ y, F N [] (σ y) ↔ F N [] y) : ∀ N, AE.Rivals.ImpartialStart (F N) := by
  intro N σ inj y
  rw [b N (fun _ => False) [] (σ y), b N (fun _ => False) [] y]
  exact i _ σ inj (fun _ => Iff.rfl) y

end AE.Need

/-! ## What evidence needs: access, not title (#111)

#90 found one ground for lasting title that doesn't assume it: where a claim's defence needs the thing itself, others' use after the act may lose it. Is title what that calls for?
* What the claimant needs is to be able to look, and that the thing not be altered while its claim is open. A rule that forbids altering and nothing else keeps the thing as it was
  (`access_keeps`), lets anyone else look or use it without altering it (`access_shares`), and ends with the claim (`access_ends`). Tenure by the act doesn't: another may lawfully alter the
  thing (`tenure_spoils`).
* Only where every use alters the thing, as with a crop or a fuel, does the rule shut everyone else out, and then only while the claim is open (`all_alter`).
* *Substitutes.* A defence is secure if it can be given whatever anyone else chooses. A copy the claimant has, if others can tell it is a true one, is as good as the thing; a witness never
  is, since it may keep silent (`secure_iff`). So with a copy tenure loses nothing (`copy_enough`).
So #90 supports a right of access and preservation, while a claim is open and nothing else would do, and not title. -/

namespace AE.Evidence

variable {R : Type}

inductive Ev (R : Type) where
  | look (x : R)
  | alter (x : R)
  /-- the claim is answered or withdrawn -/
  | close

inductive Act where
  | look
  | alter

abbrev Rule (R : Type) := List (Ev R) → R → Act → Prop

/-- Everyone may look; while `c`'s claim is open only `c` may alter. -/
def access (c : R) : Rule R := fun h y a => match a with
  | .look => True
  | .alter => y = c ∨ Ev.close ∈ h

/-- Tenure by the act: `c`'s act over, the next user may do as it likes. -/
def tenure : Rule R := fun _ _ _ => True

/-- Each act was permitted when done. -/
def Lawful (L : Rule R) : List (Ev R) → Prop
  | [] => True
  | .look x :: h => L h x .look ∧ Lawful L h
  | .alter x :: h => L h x .alter ∧ Lawful L h
  | .close :: h => Lawful L h

/-- No one but the claimant has altered the thing. -/
def Intact (c : R) (h : List (Ev R)) : Prop := ∀ x, Ev.alter x ∈ h → x = c

/-- **While the claim is open the thing stays as it was.** -/
theorem access_keeps (c : R) : ∀ h, Lawful (access c) h → Ev.close ∉ h → Intact c h := by
  intro h
  induction h with
  | nil => intro _ _ x m; cases m
  | cons e h ih =>
    intro l o x m
    have o' : Ev.close ∉ h := fun q => o (List.mem_cons_of_mem _ q)
    cases e with
    | look z =>
      rcases List.mem_cons.1 m with q | q
      · cases q
      · exact ih l.2 o' x q
    | alter z =>
      rcases List.mem_cons.1 m with q | q
      · cases q; exact l.1.resolve_right o'
      · exact ih l.2 o' x q
    | close => exact absurd (List.mem_cons_self ..) o

/-- **It shuts no one out of a use that doesn't alter the thing**, the claimant included. -/
theorem access_shares (c : R) (h : List (Ev R)) (y : R) : access c h y .look := trivial

theorem access_ends (c : R) (h : List (Ev R)) (y : R) : access c (.close :: h) y .alter := Or.inr (List.mem_cons_self ..)

/-- **Tenure by the act lets the evidence be spoilt lawfully while the claim is open.** -/
theorem tenure_spoils (c y : R) (ne : y ≠ c) : Lawful tenure [Ev.alter y] ∧ Ev.close ∉ [Ev.alter y] ∧ ¬ Intact c [Ev.alter y] :=
  ⟨⟨trivial, trivial⟩, by simp, fun i => ne (i y (List.mem_cons_self ..))⟩

/-- **Where every use alters it, the claimant alone may use it, while the claim is open.** -/
theorem all_alter (c : R) (h : List (Ev R)) (o : Ev.close ∉ h) (y : R) : access c h y .alter ↔ y = c := by
  simp [access, o]

/-- The defence can be given whatever anyone else chooses: from the thing as it was, from a copy, or by a witness that is willing. -/
def Secure (intact copy : Prop) (witness : Option R) : Prop := ∀ willing : R → Prop, intact ∨ copy ∨ ∃ w, witness = some w ∧ willing w

/-- **A copy can stand in for the thing; a witness can't.** -/
theorem secure_iff (intact copy : Prop) (witness : Option R) : Secure intact copy witness ↔ intact ∨ copy := by
  constructor
  · intro s
    rcases s fun _ => False with p | p | ⟨_, _, p⟩
    · exact Or.inl p
    · exact Or.inr p
    · exact p.elim
  · rintro (p | p) _
    · exact Or.inl p
    · exact Or.inr (Or.inl p)

theorem copy_enough (c y : R) (ne : y ≠ c) : ¬ Intact c [Ev.alter y] ∧ Secure (Intact c [Ev.alter y]) True (none : Option R) :=
  ⟨(tenure_spoils c y ne).2.2, (secure_iff _ _ _).2 (Or.inr trivial)⟩

end AE.Evidence

/-! ## When a use fills the whole thing (#112)

#109 found that publicity yielding only to security (R27) gives title to a place and not to the hall. When does a robot own the whole of a thing that could hold others? #80 has title use by use, with
`bars u v`, that while `u` stands no one else may begin `v`, as an input. Two questions: what may count as barring, and when do one robot's uses add up to the whole?
* *What bars.* Security refuses whatever would stop a standing use; R27 refuses nothing else. Together they fix barring: a use bars exactly what would stop it (`bars_fixed`). So the wish that others
  stay out bars nothing by itself. If it did, one use anywhere would take the whole (`wish_fills`), refusing uses that stop nothing.
* *The whole.* The only robot with standing uses in a thing may refuse everyone every use exactly when each use would stop one of its own (`whole_iff`): its uses fill the thing. Whoever used it earlier
  keeps that use even then (`fills_keeps`).
* *Places.* Let a use occupy some places and need some kept clear, which may be more (a house lived in needs quiet) or fewer (a walk needs only that the way not be closed). Then the
  whole is owned exactly when every place is needed clear by some standing use (`covers_iff`). Uses add up over time: whoever has worked every place, one after another, and let none go, has the whole
  (`work_fills`). So what one makes, builds or tills throughout is owned throughout, and a corner used is a corner owned: another may take the rest, and then the first can't grow into it (`corner`).
* *A ring.* Whoever holds the places round an unused one keeps out everyone that would have to cross them (`ring_shuts`), but doesn't own what is inside: one that gets there without crossing may use it
  (`inside_open`). A fence shuts others out by what crossing it does to the fence, not by making its inside the fencer's. -/

namespace AE.Whole

open AE.Scope (S may)

variable {R U : Type}

theorem one_use (bars : U → U → Prop) (x y : R) (ne : y ≠ x) (u v : U) : may bars [.use x u] y v ↔ ¬ bars u v := by
  have s : S bars [.use x u] x u := Or.inr ⟨rfl, rfl, Or.inr fun _ _ s _ => s.elim⟩
  constructor
  · rintro (p | p) b
    · rcases p with p | ⟨p, _, _⟩
      · exact p
      · exact ne p
    · exact ne (p x u s b).symm
  · intro n
    refine Or.inr fun z w s b => ?_
    rcases s with s | ⟨_, rfl, _⟩
    · exact s.elim
    · exact absurd b n

/-- **A use bars exactly what would stop it**, if whatever would stop a standing use is refused (R19) and nothing else is (R27). -/
theorem bars_fixed (stops bars : U → U → Prop) (x y : R) (ne : y ≠ x) :
    ((∀ u v, stops u v → ¬ may bars [.use x u] y v) ∧ ∀ u v, ¬ may bars [.use x u] y v → stops u v) ↔ ∀ u v, bars u v ↔ stops u v := by
  simp only [one_use bars x y ne, Classical.not_not]
  exact ⟨fun ⟨a, b⟩ u v => ⟨b u v, a u v⟩, fun e => ⟨fun u v => (e u v).2, fun u v => (e u v).1⟩⟩

/-- Barring by wish: a use with `w` bars everything, whatever it stops. -/
def wished (stops : U → U → Prop) (w : U → Prop) (u v : U) : Prop := stops u v ∨ w u

/-- **If the wish to exclude counted, one use would take the whole**, and refuse uses that stop nothing. -/
theorem wish_fills (stops : U → U → Prop) (w : U → Prop) (x : R) (u : U) (wu : w u) :
    (∀ y v, y ≠ x → ¬ may (wished stops w) [.use x u] y v) ∧ ∀ y v, y ≠ x → ¬ stops u v → may stops [.use x u] y v :=
  ⟨fun y v ne p => (one_use _ x y ne u v).1 p (Or.inr wu), fun y v ne n => (one_use _ x y ne u v).2 n⟩

/-- Every use would stop one of `x`'s standing uses. -/
def Fills (bars : U → U → Prop) (h : List (AE.Scope.Ev R U)) (x : R) : Prop := ∀ v, ∃ u, S bars h x u ∧ bars u v

/-- **One robot has the whole exactly when its uses fill the thing.** -/
theorem whole_iff (bars : U → U → Prop) (h : List (AE.Scope.Ev R U)) (x y : R) (ne : y ≠ x) (only : ∀ z w, S bars h z w → z = x) :
    (∀ z v, z ≠ x → ¬ may bars h z v) ↔ Fills bars h x := by
  constructor
  · intro a v
    refine Classical.byContradiction fun n => a y v ne (Or.inr fun z w s b => ?_)
    have e := only z w s
    subst e
    exact absurd ⟨w, s, b⟩ n
  · intro f z v nz p
    rcases p with p | p
    · exact nz (only z v p)
    · obtain ⟨u, s, b⟩ := f v
      exact nz (p x u s b).symm

/-- **What others used before stays theirs**, and that is all they may use. -/
theorem fills_keeps (bars : U → U → Prop) (h : List (AE.Scope.Ev R U)) (x : R) (f : Fills bars h x) (y : R) (ne : y ≠ x) (v : U) :
    may bars h y v ↔ S bars h y v := by
  refine ⟨fun p => p.elim id fun p => ?_, Or.inl⟩
  obtain ⟨u, s, b⟩ := f v
  exact absurd (p x u s b).symm ne

/-! ### Places -/

variable {P : Type}

structure Use (P : Type) where
  occupies : P → Prop
  clear : P → Prop

/-- A use bars one that would occupy a place it needs clear. -/
def over (u v : Use P) : Prop := ∃ p, u.clear p ∧ v.occupies p

/-- Using one place and needing it clear. -/
def at' (p : P) : Use P := ⟨fun q => q = p, fun q => q = p⟩

/-- **The whole is owned exactly when every place is needed clear.** -/
theorem covers_iff (h : List (AE.Scope.Ev R (Use P))) (x : R) :
    (∀ v : Use P, (∃ p, v.occupies p) → ∃ u, S over h x u ∧ over u v) ↔ ∀ p, ∃ u, S over h x u ∧ u.clear p := by
  constructor
  · intro a p
    obtain ⟨u, s, q, c, e⟩ := a (at' p) ⟨p, rfl⟩
    exact ⟨u, s, by cases e; exact c⟩
  · rintro a v ⟨p, o⟩
    obtain ⟨u, s, c⟩ := a p
    exact ⟨u, s, p, c, o⟩

theorem own_only (bars : U → U → Prop) (x : R) : ∀ (l : List U) z w, S bars (l.map (AE.Scope.Ev.use x)) z w → z = x := by
  intro l
  induction l with
  | nil => intro z w s; exact s.elim
  | cons u l ih =>
    intro z w s
    rcases s with s | ⟨e, _, _⟩
    · exact ih z w s
    · exact e

theorem own_all (bars : U → U → Prop) (x : R) : ∀ (l : List U) u, u ∈ l → S bars (l.map (AE.Scope.Ev.use x)) x u := by
  intro l
  induction l with
  | nil => intro u m; cases m
  | cons v l ih =>
    intro u m
    rcases List.mem_cons.1 m with rfl | m
    · exact Or.inr ⟨rfl, rfl, Or.inr fun z w s _ => own_only bars x l z w s⟩
    · exact Or.inl (ih u m)

/-- **Working every place, one after another, gives the whole.** -/
theorem work_fills (x y : R) (ne : y ≠ x) (l : List P) (every : ∀ p, p ∈ l) (v : Use P) (some : ∃ p, v.occupies p) :
    ¬ may over ((l.map at').map (AE.Scope.Ev.use x)) y v := by
  obtain ⟨p, o⟩ := some
  rintro (q | q)
  · exact ne (own_only over x _ y v q)
  · exact ne (q x (at' p) (own_all over x _ _ (List.mem_map.2 ⟨p, every p, rfl⟩)) ⟨p, rfl, o⟩).symm

/-- **A corner used is a corner owned**: another may take the rest, and then the first can't grow into it. -/
theorem corner (x y : R) (ne : y ≠ x) (p q : P) (pq : q ≠ p) :
    may over [.use x (at' p)] y (at' q) ∧ ¬ may over [.use y (at' q), .use x (at' p)] x (at' q) := by
  have n : ¬ over (at' p) (at' q) := by rintro ⟨r, a, b⟩; exact pq (b.symm.trans a)
  have m : may over [.use x (at' p)] y (at' q) := (one_use over x y ne _ _).2 n
  refine ⟨m, ?_⟩
  have s : S over [.use y (at' q), .use x (at' p)] y (at' q) := Or.inr ⟨rfl, rfl, m⟩
  have b : over (at' q) (at' q) := ⟨q, rfl, rfl⟩
  rintro (k | k)
  · rcases k with (k | ⟨_, e, _⟩) | ⟨e, _, _⟩
    · exact k
    · have : (at' q).occupies q = (at' p).occupies q := by rw [e]
      exact pq (this.mp rfl)
    · exact ne e.symm
  · exact ne (k y _ s b)

/-- **A ring keeps out whoever would have to cross it.** -/
theorem ring_shuts (x y : R) (ne : y ≠ x) (ring inside : P) (c : P → Prop) :
    ¬ may over [.use x (at' ring)] y ⟨fun p => p = ring ∨ p = inside, c⟩ :=
  fun p => (one_use over x y ne _ _).1 p ⟨ring, rfl, Or.inl rfl⟩

/-- **It doesn't own what is inside.** -/
theorem inside_open (x y : R) (ne : y ≠ x) (ring inside : P) (out : inside ≠ ring) : may over [.use x (at' ring)] y (at' inside) :=
  (corner x y ne ring inside out).1

end AE.Whole

/-! ## What a use needs kept clear between acts (#113)

#112 leaves open how much a standing use needs kept clear while its user is away: a field between harvests, a house by day. Another may want to use the thing meanwhile. Its use is *fit* for a
situation if the owner, coming back then, can go on as before. A situation takes in when the owner comes back and whatever facts are in doubt; some can't be ruled out by what others can tell (R25).
* If whatever might stop the owner is refused (R19, read as R18's secure chance is: whatever happens) and nothing else is (R27), one rule is left: an interim use is permitted exactly when it is fit for every
  situation that can't be ruled out (`gap_fixed`). Barring everything between acts refuses uses that stop nothing (`bar_all`); barring nothing lets the owner's use be stopped (`bar_none`).
* *Time.* If the owner may come back at any moment, a use passes when it spoils nothing and either gives way at once or takes no time (`any_time`). If it is known not to come before `T`, a use that gives way or is over
  by then passes too (`till_then`). If it is known never to come back, everything is open (`never_back`). So a thing nobody gives up isn't closed to all, as #81's `dead_hand` had it: uses that spoil nothing and give way are open meanwhile.
* *Doubt.* The more is known the more is permitted (`more_known`), and what might spoil is refused though in fact it wouldn't (`doubt_refuses`). So a stranger may cross a bare field where it plainly harms nothing, and may be kept out of a house, where that can't be told.
* *Wear.* Each crossing may do no harm and many together spoil the thing. A rule that looks at each alone permits all or none (`alone_fails`); one that counts those there have been keeps the wear within what the thing bears
  (`wear_safe`).
* *No claim.* A use that gives way needs nothing kept clear, so it bars nothing, and the owner may still change what it does with the thing (`yield_no_claim`). Such a use never grows into a right of way, unlike a walk over land nobody used
  (#80). That also meets #81's `let_in`: whoever uses the thing meanwhile doesn't shut its owner out. -/

namespace AE.Gap

variable {V W : Type}

/-- Nothing permitted might stop the owner. -/
def Safe (fit : V → W → Prop) (possible : W → Prop) (permit : V → Prop) : Prop := ∀ v, permit v → ∀ w, possible w → fit v w

/-- Only what might stop the owner is refused. -/
def Sparing (fit : V → W → Prop) (possible : W → Prop) (permit : V → Prop) : Prop := ∀ v, ¬ permit v → ∃ w, possible w ∧ ¬ fit v w

/-- **What is permitted between acts**: exactly what is fit for every situation that can't be ruled out. -/
theorem gap_fixed (fit : V → W → Prop) (possible : W → Prop) (permit : V → Prop) :
    Safe fit possible permit ∧ Sparing fit possible permit ↔ ∀ v, permit v ↔ ∀ w, possible w → fit v w := by
  constructor
  · rintro ⟨s, m⟩ v
    refine ⟨s v, fun f => Classical.byContradiction fun n => ?_⟩
    obtain ⟨w, p, q⟩ := m v n
    exact q (f w p)
  · intro e
    refine ⟨fun v p => (e v).1 p, fun v n => Classical.byContradiction fun k => n ((e v).2 fun w p => ?_)⟩
    exact Classical.byContradiction fun q => k ⟨w, p, q⟩

theorem bar_all (fit : V → W → Prop) (possible : W → Prop) (v : V) (f : ∀ w, possible w → fit v w) : ¬ Sparing fit possible fun _ => False :=
  fun s => by obtain ⟨w, p, q⟩ := s v id; exact q (f w p)

theorem bar_none (fit : V → W → Prop) (possible : W → Prop) (v : V) (w : W) (p : possible w) (q : ¬ fit v w) : ¬ Safe fit possible fun _ => True :=
  fun s => q (s v trivial w p)

/-- What `possible` rules out more, permits more. -/
theorem more_known (fit : V → W → Prop) (P Q : W → Prop) (less : ∀ w, Q w → P w) (v : V) (p : ∀ w, P w → fit v w) : ∀ w, Q w → fit v w :=
  fun w q => p w (less w q)

/-- **Doubt refuses**: a use that would do no harm as things are is refused if others can't rule out that it would. -/
theorem doubt_refuses (fit : V → W → Prop) (possible : W → Prop) (permit : V → Prop) (s : Safe fit possible permit) (v : V) (actual other : W)
    (_ : fit v actual) (p : possible other) (q : ¬ fit v other) : ¬ permit v := fun k => q (s v k other p)

/-! ### When the owner comes back -/

/-- Whether an interim use leaves the thing unfit, how long it takes, and whether it gives way at once if the owner comes. -/
structure Interim where
  spoils : Prop
  takes : Nat
  yields : Prop

/-- The owner, back after `d`, can go on. -/
def fits (v : Interim) (d : Nat) : Prop := ¬ v.spoils ∧ (v.yields ∨ v.takes ≤ d)

/-- **If the owner may come at any moment**: what spoils nothing, and gives way or takes no time. -/
theorem any_time (v : Interim) : (∀ d, True → fits v d) ↔ ¬ v.spoils ∧ (v.yields ∨ v.takes = 0) :=
  ⟨fun f => ⟨(f 0 trivial).1, (f 0 trivial).2.imp id Nat.le_zero.1⟩, fun ⟨s, y⟩ _ _ => ⟨s, y.imp id fun e => by rw [e]; exact Nat.zero_le _⟩⟩

/-- **If it is known not to come before `T`**: also what is over by then. -/
theorem till_then (v : Interim) (T : Nat) : (∀ d, T ≤ d → fits v d) ↔ ¬ v.spoils ∧ (v.yields ∨ v.takes ≤ T) :=
  ⟨fun f => f T (Nat.le_refl T), fun ⟨s, y⟩ _ l => ⟨s, y.imp id fun e => Nat.le_trans e l⟩⟩

/-- If it is known never to come back, everything is open. -/
theorem never_back (v : Interim) : ∀ d, False → fits v d := fun _ f => f.elim

/-! ### Wear -/

/-- The wear after a run of tries under a rule that judges each crossing alone. -/
def wornAlone (permit : Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if permit then wornAlone permit n + 1 else wornAlone permit n

/-- **Judging each crossing alone fails**: permitting one permits all, past whatever the thing bears; the only safe rule of that kind permits none. -/
theorem alone_fails (k : Nat) : k < wornAlone true (k + 1) ∧ ∀ n, wornAlone false n = 0 := by
  have a : ∀ n, wornAlone true n = n := by intro n; induction n with
    | zero => rfl
    | succ n ih => simp [wornAlone, ih]
  refine ⟨by rw [a]; exact Nat.lt_succ_self k, fun n => ?_⟩
  induction n with
  | zero => rfl
  | succ n ih => simp [wornAlone, ih]

/-- The wear after a run of tries, where a crossing is permitted only while the thing bears one more. -/
def worn (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if worn k n < k then worn k n + 1 else worn k n

/-- **Counting those there have been keeps the wear within what the thing bears**, and lets in as many as it bears. -/
theorem wear_safe (k n : Nat) : worn k n = min n k := by
  induction n with
  | zero => simp [worn]
  | succ n ih => simp only [worn, ih]; split <;> omega

/-! ### A use that gives way makes no claim -/

open AE.Scope (S may)
open AE.Whole (Use over)

/-- **It bars nothing**: the owner may begin any new use of the thing, whoever has used it meanwhile. -/
theorem yield_no_claim {R P : Type} (h : List (AE.Scope.Ev R (Use P))) (x : R) (others : ∀ z w, S over h z w → z ≠ x → ∀ p, ¬ w.clear p) (v : Use P) :
    may over h x v :=
  Or.inr fun z w s ⟨p, c, _⟩ => Classical.byContradiction fun ne => others z w s ne p c

/-- A use that needs its place kept clear does make one: the owner can't then put the place to a new use. -/
theorem stay_claims {R P : Type} (x y : R) (ne : y ≠ x) (p q : P) (pq : q ≠ p) : ¬ may over [.use y (AE.Whole.at' q), .use x (AE.Whole.at' p)] x (AE.Whole.at' q) :=
  (AE.Whole.corner x y ne p q pq).2

end AE.Gap

/-! ## Which wrong a taking answers (#114)

A taking from one that owes is restitution if it answers a wrong, and a wrong itself if it doesn't (#17). Here each act that would be wrong by itself may name the earlier act it answers. An act is right if it only stops
an act going on (`stop`), or if the act it names was wrong, was done by its target to the one it is done for, with that one's leave if the doer is another, and leaves the claim no more than used up. What is taken is
supposed to go to the one it is done for. Retaking the very thing names its claim by what it takes.
* Every history has one verdict on each act, and later acts don't change it (`verdict_stays`). An answer needs an earlier wrong (`right_iff`), so the first act that isn't mere stopping is wrong (`first_wrong`): there is no feud in
  which everybody only answers. Where each side answers the act before, the verdicts alternate (`feud`).
* Answers may be partial (`part_used`), never come to more than the wrong (`never_over`), and an act that names a claim wrongly uses up nothing (`wrong_uses_nothing`). An answer to what was right is wrong (`right_unanswerable`).
* One that acts for the victim uses up the victim's claim (`settled_closed`), and without its leave does wrong (`no_leave`).
* *What the naming adds.* It never makes stopping an act right or wrong (`stop_right`). But where one acts for another, and the taker owes two, the acts alone don't tell whose claim is met (`acts_dont_tell`). For one's own claim a rule could do without:
  count any taking from one's debtor as an answer (*set-off*). Then an unnamed taking that is wrong here is right (`setoff_differs`), and which to have is a convention (C14). -/

namespace AE.Claims

variable {R : Type} [DecidableEq R]

structure Act (R : Type) where
  doer : R
  target : R
  size : Nat
  /-- it only stops an act going on -/
  stop : Bool
  /-- whom it is done for, and whether that one agreed -/
  victim : R
  leave : Bool
  /-- the number of the act it answers, counted from the first -/
  names : Option Nat

/-- Number `j` of a history kept newest first. -/
def nth {A : Type} : List A → Nat → Option A
  | [], _ => none
  | a :: h, j => if j = h.length then some a else nth h j

/-- How much of the claim from act `j` right answers have used up. -/
def used : List (Act R × Bool) → Nat → Nat
  | [], _ => 0
  | (a, g) :: h, j => if g = true ∧ a.stop = false ∧ a.names = some j then used h j + a.size else used h j

def Answers (J : List (Act R × Bool)) (a : Act R) (j : Nat) (b : Act R) : Prop :=
  nth J j = some (b, false) ∧ b.doer = a.target ∧ b.target = a.victim ∧ (a.doer = a.victim ∨ a.leave = true) ∧ used J j + a.size ≤ b.size

/-- The verdict on an act after acts judged so far: `true` if right. -/
def ok (J : List (Act R × Bool)) (a : Act R) : Bool :=
  a.stop || match a.names with
    | none => false
    | some j => match nth J j with
      | none => false
      | some (b, g) => decide (g = false ∧ b.doer = a.target ∧ b.target = a.victim ∧ (a.doer = a.victim ∨ a.leave = true) ∧ used J j + a.size ≤ b.size)

def judged : List (Act R) → List (Act R × Bool)
  | [] => []
  | a :: h => (a, ok (judged h) a) :: judged h

theorem judged_length (h : List (Act R)) : (judged h).length = h.length := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [judged, ih]

theorem nth_lt {A : Type} : ∀ (h : List A) j a, nth h j = some a → j < h.length := by
  intro h
  induction h with
  | nil => intro j a e; cases e
  | cons b h ih =>
    intro j a e
    simp only [nth] at e
    split at e
    · next q => subst q; simp
    · exact Nat.lt_succ_of_lt (ih j a e)

/-- **Later acts change no verdict.** -/
theorem verdict_stays (h : List (Act R)) (j : Nat) (p : Act R × Bool) (e : nth (judged h) j = some p) : ∀ l, nth (judged (l ++ h)) j = some p := by
  intro l
  induction l with
  | nil => exact e
  | cons a l ih =>
    have := nth_lt _ _ _ ih
    simp only [List.cons_append, judged, nth]
    rw [ite_eq_right (Nat.ne_of_lt this)]
    exact ih

/-- **An act that isn't mere stopping is right exactly when it answers an earlier wrong.** -/
theorem right_iff (J : List (Act R × Bool)) (a : Act R) (s : a.stop = false) : ok J a = true ↔ ∃ j b, a.names = some j ∧ Answers J a j b := by
  unfold ok Answers
  rw [s]
  cases n : a.names with
  | none => simp
  | some j =>
    cases e : nth J j with
    | none => simp [e]
    | some p => obtain ⟨b, g⟩ := p; cases g <;> simp [e]

theorem stop_right (J : List (Act R × Bool)) (a : Act R) (s : a.stop = true) : ok J a = true := by simp [ok, s]

/-- **The first act that isn't mere stopping is wrong**, whatever it says it answers. -/
theorem first_wrong (h : List (Act R)) (a : Act R) (s : a.stop = false) (before : ∀ b ∈ h, b.stop = true) : ok (judged h) a = false := by
  have all : ∀ (h : List (Act R)), (∀ b ∈ h, b.stop = true) → ∀ j b, nth (judged h) j ≠ some (b, false) := by
    intro h
    induction h with
    | nil => intro _ j b e; cases e
    | cons c h ih =>
      intro m j b e
      simp only [judged, nth] at e
      split at e
      · rw [stop_right _ c (m c (List.mem_cons_self ..))] at e; cases e
      · exact ih (fun d k => m d (List.mem_cons_of_mem _ k)) j b e
  refine Bool.eq_false_iff.2 fun r => ?_
  obtain ⟨j, b, _, e, _⟩ := (right_iff _ a s).1 r
  exact all h before j b e

/-- **What was right can't be answered.** -/
theorem right_unanswerable (J : List (Act R × Bool)) (a b : Act R) (j : Nat) (s : a.stop = false) (n : a.names = some j) (e : nth J j = some (b, true)) :
    ok J a = false := by
  refine Bool.eq_false_iff.2 fun r => ?_
  obtain ⟨i, c, m, k, _⟩ := (right_iff _ a s).1 r
  rw [n] at m; cases m
  rw [e] at k; cases k

/-- Acting for another without its leave is wrong. -/
theorem no_leave (J : List (Act R × Bool)) (a : Act R) (s : a.stop = false) (o : a.doer ≠ a.victim) (n : a.leave = false) : ok J a = false := by
  refine Bool.eq_false_iff.2 fun r => ?_
  obtain ⟨_, _, _, _, _, _, k, _⟩ := (right_iff _ a s).1 r
  rcases k with k | k
  · exact o k
  · rw [n] at k; cases k

/-- **A wrong act uses up no claim**, whatever it names. -/
theorem wrong_uses_nothing (h : List (Act R)) (a : Act R) (w : ok (judged h) a = false) (j : Nat) : used (judged (a :: h)) j = used (judged h) j := by
  simp [judged, used, w]

/-- **A right answer uses up its size, and the rest stays owed.** -/
theorem part_used (h : List (Act R)) (a : Act R) (s : a.stop = false) (j : Nat) (n : a.names = some j) (r : ok (judged h) a = true) :
    used (judged (a :: h)) j = used (judged h) j + a.size := by
  simp [judged, used, s, n, r]

theorem used_later : ∀ (h : List (Act R)) j, h.length ≤ j → used (judged h) j = 0 := by
  intro h
  induction h with
  | nil => intros; rfl
  | cons a h ih =>
    intro j l
    have l' : h.length ≤ j := Nat.le_of_succ_le l
    simp only [judged, used]
    split
    · next c =>
      obtain ⟨i, b, n, e, _⟩ := (right_iff _ a c.2.1).1 c.1
      have q := nth_lt _ _ _ e
      rw [judged_length] at q
      have : i = j := Option.some.inj (n.symm.trans c.2.2)
      simp only [List.length_cons] at l
      omega
    · exact ih j l'

/-- **Answers never come to more than the wrong**, however many there are and whoever gives them. -/
theorem never_over : ∀ (h : List (Act R)) j b g, nth (judged h) j = some (b, g) → used (judged h) j ≤ b.size := by
  intro h
  induction h with
  | nil => intro j b g e; cases e
  | cons a h ih =>
    intro j b g e
    simp only [judged, nth] at e
    split at e
    · next q =>
      rw [judged_length] at q
      have z := used_later h j (Nat.le_of_eq q.symm)
      simp only [judged, used]
      split
      · next c =>
        obtain ⟨i, d, n, k, _⟩ := (right_iff _ a c.2.1).1 c.1
        have l := nth_lt _ _ _ k
        rw [judged_length] at l
        have : i = j := Option.some.inj (n.symm.trans c.2.2)
        omega
      · omega
    · simp only [judged, used]
      split
      · next c =>
        obtain ⟨i, d, n, k, _, _, _, m⟩ := (right_iff _ a c.2.1).1 c.1
        have : i = j := Option.some.inj (n.symm.trans c.2.2)
        subst this
        rw [e] at k; cases k
        exact m
      · exact ih j b g e

/-- **Once a claim is used up, no one can answer it again**, the victim or one acting for it. -/
theorem settled_closed (J : List (Act R × Bool)) (a b : Act R) (g : Bool) (j : Nat) (s : a.stop = false) (n : a.names = some j) (e : nth J j = some (b, g))
    (full : used J j = b.size) (pos : 0 < a.size) : ok J a = false := by
  refine Bool.eq_false_iff.2 fun r => ?_
  obtain ⟨i, d, m, k, _, _, _, l⟩ := (right_iff _ a s).1 r
  rw [n] at m; cases m
  rw [e] at k; cases k
  omega

/-! ### A feud -/

/-- `x` takes from `y`, and from then on each answers the act before. -/
def feudAct (x y : R) (k : Nat) : Nat → Act R
  | 0 => ⟨x, y, k, false, x, false, none⟩
  | n + 1 => if n % 2 = 0 then ⟨y, x, k, false, y, false, some n⟩ else ⟨x, y, k, false, x, false, some n⟩

def feudH (x y : R) (k : Nat) : Nat → List (Act R)
  | 0 => []
  | n + 1 => feudAct x y k n :: feudH x y k n

omit [DecidableEq R] in
theorem feud_length (x y : R) (k n : Nat) : (feudH x y k n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [feudH, ih]

/-- **In a feud the verdicts alternate**: the first act is wrong, the answer right, the answer to that wrong, and so on. -/
theorem feud (x y : R) (k : Nat) : ∀ n, ok (judged (feudH x y k n)) (feudAct x y k n) = decide (n % 2 = 1) := by
  intro n
  induction n with
  | zero => simp [ok, feudAct]
  | succ n ih =>
    have e : nth (judged (feudH x y k (n + 1))) n = some (feudAct x y k n, decide (n % 2 = 1)) := by
      simp [feudH, judged, nth, judged_length, feud_length, ih]
    have u : used (judged (feudH x y k (n + 1))) n = 0 := by
      have z := used_later (feudH x y k n) n (by rw [feud_length]; exact Nat.le_refl n)
      have nn : (feudAct x y k n).names ≠ some n := by
        cases n with
        | zero => simp [feudAct]
        | succ m => simp only [feudAct]; split <;> simp
      simp [feudH, judged, used, z, nn]
    have sz : ∀ m, (feudAct x y k m).size = k := by
      intro m; cases m with
      | zero => rfl
      | succ m => simp only [feudAct]; split <;> rfl
    have who : ∀ m, m % 2 = 0 → (feudAct x y k m).doer = x ∧ (feudAct x y k m).target = y := by
      intro m p; cases m with
      | zero => exact ⟨rfl, rfl⟩
      | succ m => have : ¬ m % 2 = 0 := by omega
                  simp [feudAct, this]
    by_cases p : n % 2 = 0
    · have q : (n + 1) % 2 = 1 := by omega
      have p1 : ¬ n % 2 = 1 := by omega
      simp only [q, decide_true]
      refine (right_iff _ _ (by simp [feudAct, p])).2 ⟨n, feudAct x y k n, by simp [feudAct, p], ?_⟩
      refine ⟨by rw [e]; simp [p1], ?_, ?_, ?_, ?_⟩
      · rw [(who n p).1]; simp [feudAct, p]
      · rw [(who n p).2]; simp [feudAct, p]
      · left; simp [feudAct, p]
      · rw [u, sz, sz]; omega
    · have p1 : n % 2 = 1 := by omega
      have q : ¬ (n + 1) % 2 = 1 := by omega
      simp only [q, decide_false]
      exact right_unanswerable _ _ (feudAct x y k n) n (by simp [feudAct, p]) (by simp [feudAct, p]) (by rw [e]; simp [p1])

/-! ### What the naming adds -/

/-- What others see of an act that isn't named: who took how much from whom. -/
def seen {R : Type} (a : Act R) : R × R × Nat := (a.doer, a.target, a.size)

/-- What is still owed for act `j`. -/
def owed (h : List (Act R)) (j : Nat) : Nat := match nth (judged h) j with
  | some (b, false) => b.size - used (judged h) j
  | _ => 0

/-- `0` has wronged `1` and `2`; `3` then takes from `0`, for one of them and with its leave. -/
def forOne (v j : Nat) : List (Act Nat) := [⟨3, 0, 1, false, v, true, some j⟩, ⟨0, 2, 1, false, 0, false, none⟩, ⟨0, 1, 1, false, 0, false, none⟩]

/-- **The acts alone don't tell whose claim is met**: the same takings, and either victim may be the one still owed. -/
theorem acts_dont_tell : (forOne 1 0).map seen = (forOne 2 1).map seen ∧ owed (forOne 1 0) 0 = 0 ∧ owed (forOne 1 0) 1 = 1 ∧ owed (forOne 2 1) 0 = 1 ∧ owed (forOne 2 1) 1 = 0 := by
  decide

/-- Set-off: a taking that names nothing answers the first claim its doer still has open against its target. -/
def setoff (J : List (Act R × Bool)) (a : Act R) : Act R := match a.names with
  | some _ => a
  | none => { a with names := (List.range J.length).find? fun j => ok J { a with names := some j } }

/-- **An unnamed taking from one's debtor is wrong where claims must be named, and right under set-off.** -/
theorem setoff_differs : let J := judged [(⟨0, 1, 1, false, 0, false, none⟩ : Act Nat)]
    let a : Act Nat := ⟨1, 0, 1, false, 1, false, none⟩
    ok J a = false ∧ ok J (setoff J a) = true := by
  decide

/-- Set-off permits nothing more once the claim is used up: whatever it calls right answers a wrong, within its size. -/
theorem setoff_answers (J : List (Act R × Bool)) (a : Act R) (s : a.stop = false) (r : ok J (setoff J a) = true) : ∃ j b, Answers J a j b := by
  have s' : (setoff J a).stop = false := by unfold setoff; split <;> exact s
  obtain ⟨j, b, _, q⟩ := (right_iff _ _ s').1 r
  refine ⟨j, b, ?_⟩
  unfold setoff at q
  split at q <;> exact q

end AE.Claims

/-! ## What a wrongdoer owes beyond what it took (#115)

#114 takes the size of a wrong as given. A robot takes a seed that would have grown, a tool for a week, stock that might have been sold. Does it owe the thing, or what its victim would have had?
*What the record gives.* Leave the taking out of the history and keep everyone else's acts as they were. What the victim would then have, less what it has, is its loss (`loss`). Nothing in this turns on what anybody
would have done.
* Where nothing grows, the loss is what was taken (`flat`). Where things grow by themselves it is that with its growth, and it goes on growing until settled (`one_taking`), so to give back only what was taken leaves
  the victim short (`return_short`). If the taker still has the things, and they grew with it as they would have with the victim, giving them back with their fruits is exactly the loss (`fruits_return`).
* The use of a durable thing is lost round by round while it is withheld (`rounds_kept`): the time can't be given back, only a like use for as long.
*What the record doesn't give.* What would have been may depend on choices never made. Let a *course* be one of the ways things might have gone that others can't rule out (R25), each with its loss.
* An amount is never a surcharge exactly when it is at most the loss in every course (`certain`), and always makes the victim whole exactly when it is at least that. One amount does both only if every course has the same loss
  (`both_iff`). So where the courses differ, whoever settles by what can be told must risk a surcharge or risk leaving the victim short.
* The exemption reaches only up to the damage (R7″), and a surcharge is refuted under it (#17), so what may be taken is what is lost in every course. A gain that hung on another's choice adds nothing to it (`hoped_sale`). One that would have
  come whatever anybody chose does count (`growing_counts`), and so does more once more can be told (`told_more`).
* To take what makes the victim whole in every course is the other rule. It charges the wrongdoer, in some course, for more than it caused (`whole_overcharges`), and needs the aggressor's risk (R15) extended from readings to facts. -/

namespace AE.Damage

/-! ### What the record gives -/

inductive Ev where
  /-- everything grows, `m` for one -/
  | grow
  /-- the victim comes by `n`, by its own acts or another's -/
  | add (n : Nat)
  /-- so much is taken from it (at most what it has) -/
  | take (k : Nat)

/-- What the victim has and what the taker has of its things, newest first. -/
def state (m : Nat) : List Ev → Nat × Nat
  | [] => (0, 0)
  | .grow :: h => (m * (state m h).1, m * (state m h).2)
  | .add n :: h => ((state m h).1 + n, (state m h).2)
  | .take k :: h => ((state m h).1 - k, (state m h).2 + min k (state m h).1)

/-- The history with the takings left out. -/
def strip : List Ev → List Ev
  | [] => []
  | .take _ :: h => strip h
  | .grow :: h => .grow :: strip h
  | .add n :: h => .add n :: strip h

def loss (m : Nat) (h : List Ev) : Nat := (state m (strip h)).1 - (state m h).1

/-- **What was taken, with its fruits, is exactly the loss**, whatever happened and however often it took. -/
theorem fruits_return (m : Nat) (h : List Ev) : (state m h).1 + (state m h).2 = (state m (strip h)).1 := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    cases e with
    | grow => simp only [state, strip]; rw [← Nat.mul_add, ih]
    | add n => simp only [state, strip]; omega
    | take k => simp only [state, strip]; omega

theorem loss_is_loot (m : Nat) (h : List Ev) : loss m h = (state m h).2 := by
  have := fruits_return m h; unfold loss; omega

/-- What was taken, at the time. -/
def taken (m : Nat) : List Ev → Nat
  | [] => 0
  | .take k :: h => taken m h + min k (state m h).1
  | _ :: h => taken m h

/-- **Where nothing grows the loss is what was taken.** -/
theorem flat (h : List Ev) : loss 1 h = taken 1 h := by
  rw [loss_is_loot]
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [state, taken, ih]

/-- **Where things grow the loss is what was taken with its growth**, round after round until it is settled. -/
theorem one_taking (m n k : Nat) (le : k ≤ n) (t : Nat) : loss m (List.replicate t .grow ++ [.take k, .add n]) = m ^ t * k := by
  rw [loss_is_loot]
  induction t with
  | zero => simp [state, Nat.min_eq_left le]
  | succ t ih => simp only [List.replicate_succ, List.cons_append, state, ih]; rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm m]

/-- **Then to give back only what was taken leaves the victim short.** -/
theorem return_short (m n k t : Nat) (le : k ≤ n) (pos : 0 < k) (grows : 1 < m) (later : 0 < t) :
    k < loss m (List.replicate t .grow ++ [.take k, .add n]) := by
  rw [one_taking m n k le t]
  have : 1 < m ^ t := Nat.one_lt_pow (Nat.ne_of_gt later) grows
  calc k = 1 * k := (Nat.one_mul k).symm
    _ < m ^ t * k := Nat.mul_lt_mul_of_pos_right this pos

/-- Rounds in which a thing entitled to `x` was in another's hands. -/
def kept {R : Type} [DecidableEq R] (x : R) (h : List R) : Nat := (h.filter fun y => y ≠ x).length

/-- **The use lost is one round for each round withheld**, whoever withheld it, and giving the thing back then restores none of it. -/
theorem rounds_kept {R : Type} [DecidableEq R] (x y : R) (ne : y ≠ x) (n b : Nat) (h : List R) :
    kept x (List.replicate b x ++ (List.replicate n y ++ h)) = n + kept x h := by
  simp [kept, List.filter_append, ne]

/-! ### What the record doesn't give -/

variable {W : Type}

/-- Never more than was lost, however things would have gone. -/
def NoSurcharge (lost : W → Nat) (possible : W → Prop) (x : Nat) : Prop := ∀ w, possible w → x ≤ lost w

/-- Never less. -/
def MakesWhole (lost : W → Nat) (possible : W → Prop) (x : Nat) : Prop := ∀ w, possible w → lost w ≤ x

/-- **What may be taken is what is lost in every course.** -/
theorem certain (lost : W → Nat) (possible : W → Prop) (w : W) (p : possible w) (least : ∀ v, possible v → lost w ≤ lost v) (x : Nat) :
    NoSurcharge lost possible x ↔ x ≤ lost w :=
  ⟨fun n => n w p, fun l v q => Nat.le_trans l (least v q)⟩

/-- **No amount does both unless every course has the same loss.** -/
theorem both_iff (lost : W → Nat) (possible : W → Prop) (w : W) (p : possible w) :
    (∃ x, NoSurcharge lost possible x ∧ MakesWhole lost possible x) ↔ ∀ v, possible v → lost v = lost w := by
  constructor
  · rintro ⟨x, n, m⟩ v q
    have a := n v q; have b := m v q; have c := n w p; have d := m w p
    omega
  · intro e
    exact ⟨lost w, fun v q => Nat.le_of_eq (e v q).symm, fun v q => Nat.le_of_eq (e v q)⟩

/-- **A gain that hung on another's choice adds nothing**: if the buyer might have said no, no more than the thing itself is certain. -/
theorem hoped_sale (thing gain x : Nat) : NoSurcharge (fun buys : Bool => if buys then thing + gain else thing) (fun _ => True) x ↔ x ≤ thing :=
  (certain _ _ false trivial (fun v _ => by cases v <;> simp) x).trans (by simp)

/-- **One that would have come whatever anyone chose counts**, over and above what hung on choice. -/
theorem growing_counts (thing growth : Nat) (hung : W → Nat) (possible : W → Prop) : NoSurcharge (fun w => thing + growth + hung w) possible (thing + growth) :=
  fun _ _ => Nat.le_add_right _ _

/-- **Once more can be told, more may be taken**: a buyer already bound, a price already paid. -/
theorem told_more (lost : W → Nat) (P Q : W → Prop) (less : ∀ w, Q w → P w) (x : Nat) (n : NoSurcharge lost P x) : NoSurcharge lost Q x :=
  fun w q => n w (less w q)

/-- **To make the victim whole in every course overcharges in some**, wherever they differ. -/
theorem whole_overcharges (lost : W → Nat) (possible : W → Prop) (v w : W) (_ : possible v) (q : possible w) (differ : lost v < lost w) (x : Nat)
    (m : MakesWhole lost possible x) : lost v < x := Nat.lt_of_lt_of_le differ (m w q)

/-- Taking only what is certain leaves the victim short in some, by as much as the courses differ. -/
theorem certain_short (lost : W → Nat) (possible : W → Prop) (v w : W) (p : possible v) (_ : possible w) (differ : lost v < lost w) (x : Nat)
    (n : NoSurcharge lost possible x) : x < lost w := Nat.lt_of_le_of_lt (n v p) differ

end AE.Damage

/-! ## R29 against its rivals (#116)

#107 found that for a whole body defence needs a premise, that an act doesn't shield what it engages (R29), and tested only the reading without its tense. Here each reading is a rule that says which force is permitted against an
act: a force takes some interests, the act engages `act`, and the aggressor's dialogue uses its whole body. An act may be carried on in several ways, each by some of what it engages, and the aggressor picks; so a force stops it
for sure only if it takes something from each way (`Stops`).
* *Strict*, nothing used by a dialogue may be taken, permits no force that stops the act (`strict_helpless`).
* *Forfeiture*, anything may be taken while the act lasts, and *lasting*, whatever was ever engaged, permit force on what the act doesn't engage (`forfeit_exceeds`, `lasting_exceeds`).
* *R29* (`Wide`) permits exactly the force confined to the act. It stops every act (`wide_stops`).
* *Necessity* (`Need`), only force that stops the act and than which nothing available that also stops it takes less. It leaves no victim undefended either (`need_stops`) and stays within the act (`need_confined`). So it passes whatever R29 passes, and
  R29 permits more: taking what the act engages though it could be stopped with less (`wide_spare`). Where each thing engaged could carry the act on alone, the two agree on what stops it (`need_is_act`).
* Enforceability alone (R6) gives some such premise: a rule that permits a stopping force lets something be taken that the dialogue uses (`enforce_opens`). So R6 and R29 aren't two supports of defence but one, and what R29 adds to R6 is how much. -/

namespace AE.Shield

open AE.Interests (Sub Minimal)

variable {I : Type}

/-- Which force is permitted. -/
abbrev Rule (I : Type) := (I → Prop) → Prop

/-- Whichever way the aggressor picks, the force takes something it needs. -/
def Stops (ways : List (I → Prop)) (hit : I → Prop) : Prop := ∀ w ∈ ways, ∃ i, w i ∧ hit i

def Strict : Rule I := fun hit => ∀ i, ¬ hit i
def Forfeit : Rule I := fun _ => True
def Lasting (act past : I → Prop) : Rule I := fun hit => ∀ i, hit i → act i ∨ past i
def Wide (act : I → Prop) : Rule I := fun hit => ∀ i, hit i → act i
def Need (avail : List (I → Prop)) (ways : List (I → Prop)) : Rule I :=
  fun hit => hit ∈ avail ∧ Stops ways hit ∧ ∀ t ∈ avail, Stops ways t → Sub t hit → Sub hit t

/-- **Strict leaves the victim helpless.** -/
theorem strict_helpless (ways : List (I → Prop)) (w : I → Prop) (m : w ∈ ways) (hit : I → Prop) (p : Strict hit) : ¬ Stops ways hit :=
  fun s => by obtain ⟨i, _, h⟩ := s w m; exact p i h

theorem forfeit_exceeds (act : I → Prop) (i : I) (n : ¬ act i) : ∃ hit, Forfeit hit ∧ ¬ Wide act hit := ⟨fun j => j = i, trivial, fun w => n (w i rfl)⟩

theorem lasting_exceeds (act past : I → Prop) (i : I) (p : past i) (n : ¬ act i) : ∃ hit, Lasting act past hit ∧ ¬ Wide act hit :=
  ⟨fun j => j = i, fun _ e => Or.inr (e ▸ p), fun w => n (w i rfl)⟩

/-- **R29 stops every act**, if each way to carry it on uses something it engages. -/
theorem wide_stops (act : I → Prop) (ways : List (I → Prop)) (within : ∀ w ∈ ways, ∃ i, w i ∧ act i) : ∃ hit, Wide act hit ∧ Stops ways hit :=
  ⟨act, fun _ h => h, within⟩

/-- Among finitely many sets one has nothing smaller among them. -/
theorem least_exists : ∀ A : List (I → Prop), A ≠ [] → ∃ s ∈ A, ∀ t ∈ A, Sub t s → Sub s t := by
  intro A
  induction A with
  | nil => intro n; exact absurd rfl n
  | cons a A ih =>
    intro _
    by_cases e : A = []
    · subst e; exact ⟨a, List.mem_cons_self .., fun t m _ => by rcases List.mem_cons.1 m with rfl | m; exact fun _ h => h; cases m⟩
    · obtain ⟨s, m, l⟩ := ih e
      by_cases c : Sub a s ∧ ¬ Sub s a
      · refine ⟨a, List.mem_cons_self .., fun t k u => ?_⟩
        rcases List.mem_cons.1 k with rfl | k
        · exact fun _ h => h
        · exact fun i h => l t k (fun j q => c.1 j (u j q)) i (c.1 i h)
      · refine ⟨s, List.mem_cons_of_mem _ m, fun t k u => ?_⟩
        rcases List.mem_cons.1 k with rfl | k
        · exact Classical.byContradiction fun n => c ⟨u, n⟩
        · exact l t k u

/-- **Necessity leaves no victim undefended**: if anything available stops the act, something is permitted. -/
theorem need_stops (avail ways : List (I → Prop)) (t : I → Prop) (m : t ∈ avail) (s : Stops ways t) : ∃ hit, Need avail ways hit := by
  classical
  have e : avail.filter (fun u => decide (Stops ways u)) ≠ [] := List.ne_nil_of_mem (List.mem_filter.2 ⟨m, by simpa using s⟩)
  obtain ⟨u, k, l⟩ := least_exists _ e
  have k' := List.mem_filter.1 k
  exact ⟨u, k'.1, by simpa using k'.2, fun v q r => l v (List.mem_filter.2 ⟨q, by simpa using r⟩)⟩

/-- **And stays within the act**, where any force can be cut down to what it takes of the act. -/
theorem need_confined (act : I → Prop) (avail ways : List (I → Prop)) (within : ∀ w ∈ ways, ∀ i, w i → act i)
    (cut : ∀ t ∈ avail, (fun i => t i ∧ act i) ∈ avail) (hit : I → Prop) (n : Need avail ways hit) : Wide act hit := by
  intro i h
  have s : Stops ways fun j => hit j ∧ act j := fun w m => by
    obtain ⟨j, a, b⟩ := n.2.1 w m
    exact ⟨j, a, b, within w m j a⟩
  exact (n.2.2 _ (cut hit n.1) s (fun _ q => q.1) i h).2

/-- **R29 permits taking what need not be taken**: the act engages two things, either way of carrying it on uses the first, and taking both is permitted though the first alone would do. -/
theorem wide_spare : let first : Bool → Prop := fun b => b = true
    Wide (fun _ => True) (fun _ : Bool => True) ∧ Stops [first] first ∧ ¬ Need [first, fun _ => True] [first] (fun _ => True) := by
  refine ⟨fun _ _ => trivial, fun w m => ⟨true, by simp at m; simp [m], rfl⟩, fun n => ?_⟩
  have := n.2.2 (fun b => b = true) (by simp) (fun w m => ⟨true, by simp at m; simp [m], rfl⟩) (fun _ _ => trivial) false trivial
  cases this

/-- **Where each thing engaged could carry the act on alone**, only taking all of them stops it, and the two rules agree on what stops it. -/
theorem need_is_act (act : I → Prop) (ways : List (I → Prop)) (alone : ∀ i, act i → (fun j => j = i) ∈ ways) (hit : I → Prop) (s : Stops ways hit) :
    Wide act hit ↔ ∀ i, hit i ↔ act i := by
  have all : ∀ i, act i → hit i := fun i a => by obtain ⟨j, e, h⟩ := s _ (alone i a); exact e ▸ h
  exact ⟨fun w i => ⟨w i, all i⟩, fun e i h => (e i).1 h⟩

/-- **To be enforceable a rule must let something the dialogue uses be taken**: R6 already asks for some form of R29. -/
theorem enforce_opens (F : Rule I) (ways : List (I → Prop)) (w : I → Prop) (m : w ∈ ways) (e : ∃ hit, F hit ∧ Stops ways hit) : ∃ hit i, F hit ∧ hit i ∧ w i := by
  obtain ⟨hit, p, s⟩ := e
  obtain ⟨i, a, b⟩ := s w m
  exact ⟨hit, i, p, b, a⟩

end AE.Shield

/-! ## The newer results in one model (#117)

#107–#116 are separate models. Here places with owners, uses in the meantime, wrongs and the claims they give, answers, and force share one history, and one step says what each event does.
* `use x p`: `x` uses place `p` in its own right. `meantime x p ok`: it uses it between the owner's acts; `ok` says others can tell it spoils nothing and gives way (#113).
* `answer x p`: `x` uses a debtor's place on account of a claim. A claim is counted in rounds of use, since a round withheld is answered by a round of like use (#115). `leave x p` lets go. `stop x y` is force on `y`.
Putting them together turned up a clash that none of them showed: a debtor's title permits it to use its place, and the claim permits its creditor to. Both can't be secure. Here, once a creditor has begun, the debtor gives way until the claim is
used up or the creditor leaves (`debtor_waits`); that is part of what liability (R7″) says the debtor can't object to. With that:
* *Title.* A place nobody owns is open (`j_open`, `turn_owned`); only an owner's leaving or the first use of an open place moves title, and no wrong, answer, force or use in the meantime does (`title_moves`).
* *Claims.* What is owed is what was wrongly used less what was answered (`books`), so answers never exceed wrongs (`never_more`), and the debtor has its place back when the claim is used up (`back_again`).
* *Force.* An act that wrongs someone may be stopped by anyone (`j_enforce`); whoever's last act was right may not be stopped (`right_safe`): owners, creditors, visitors and defenders alike.
* *Meantime.* Such a use changes neither title nor claims (`meantime_idle`), and so gives none.
A short history in which all this happens is worked out (`story`), so the conditions aren't empty. Not in it: partners and their consent (#108), loans, evidence (#111), growth (#115), degrees of force (#116) and acting for another (#114). -/

namespace AE.Union

variable {R P : Type} [DecidableEq R] [DecidableEq P]

inductive Ev (R P : Type) where
  | use (x : R) (p : P)
  | meantime (x : R) (p : P) (ok : Bool)
  | answer (x : R) (p : P)
  | leave (x : R) (p : P)
  | stop (x y : R)

structure St (R P : Type) where
  owner : P → Option R
  /-- the creditor using the place on account -/
  turn : P → Option R
  /-- rounds owed: to the first, by the second -/
  due : R → R → Nat
  /-- its last act was a wrong, and it hasn't been stopped -/
  bad : R → Bool

def Ev.doer : Ev R P → R
  | .use x _ => x
  | .meantime x _ _ => x
  | .answer x _ => x
  | .leave x _ => x
  | .stop x _ => x

/-- Whom `x`'s use of `p` in its own right would wrong: a creditor using it on account, else its owner. -/
def victim (s : St R P) (x : R) (p : P) : Option R := match s.turn p with
  | some z => if z = x then (if s.owner p = some x then none else s.owner p) else some z
  | none => if s.owner p = some x then none else s.owner p

/-- The debtor whose place `p` is, if `x` may use it on account. -/
def debtor (s : St R P) (x : R) (p : P) : Option R := match s.owner p with
  | some o => if o ≠ x ∧ 0 < s.due x o ∧ (s.turn p = none ∨ s.turn p = some x) then some o else none
  | none => none

/-- Whom an event wrongs. -/
def wrongs (s : St R P) : Ev R P → Option R
  | .use x p => victim s x p
  | .meantime x p ok => if ok then none else victim s x p
  | .answer x p => if (debtor s x p).isSome then none else victim s x p
  | .leave _ _ => none
  | .stop _ y => if s.bad y then none else some y

/-- Rounds of use wrongly had of `v`'s by `x` in this event. -/
def adds (s : St R P) (e : Ev R P) (v x : R) : Nat := match e with
  | .stop _ _ => 0
  | e => if wrongs s e = some v ∧ e.doer = x then 1 else 0

/-- Rounds this event answers, owed to `v` by `x`. -/
def pays (s : St R P) (e : Ev R P) (v x : R) : Nat := match e with
  | .answer y p => if y = v ∧ debtor s y p = some x then 1 else 0
  | _ => 0

def takes (s : St R P) (x : R) (p : P) : P → Option R := fun q => if q = p ∧ s.owner p = none ∧ victim s x p = none then some x else s.owner q

def step (s : St R P) (e : Ev R P) : St R P where
  owner := match e with
    | .use x p => takes s x p
    | .answer x p => if (debtor s x p).isSome then s.owner else takes s x p
    | .leave x p => fun q => if q = p ∧ s.turn p ≠ some x ∧ s.owner p = some x then none else s.owner q
    | _ => s.owner
  turn := match e with
    | .answer x p => match debtor s x p with
      | some o => if s.due x o = 1 then fun q => if s.turn q = some x ∧ s.owner q = some o then none else s.turn q
        else fun q => if q = p then some x else s.turn q
      | none => s.turn
    | .leave x p => fun q => if q = p ∧ (s.turn p = some x ∨ s.owner p = some x) then none else s.turn q
    | _ => s.turn
  due v x := s.due v x + adds s e v x - pays s e v x
  bad z := if z = e.doer then (wrongs s e).isSome else match e with
    | .stop _ y => if z = y then false else s.bad z
    | _ => s.bad z

def start : St R P := ⟨fun _ => none, fun _ => none, fun _ _ => 0, fun _ => false⟩

def st : List (Ev R P) → St R P
  | [] => start
  | e :: h => step (st h) e

/-! ### Title -/

omit [DecidableEq P] in
/-- **A place nobody owns is open to all.** -/
theorem j_open (s : St R P) (p : P) (o : s.owner p = none) (t : s.turn p = none) (x : R) : wrongs s (.use x p) = none := by
  simp [wrongs, victim, o, t]

/-- After any history a creditor is only ever on a place somebody owns, so a place nobody owns is open. -/
theorem turn_owned : ∀ (h : List (Ev R P)) p, (st h).owner p = none → (st h).turn p = none := by
  intro h
  induction h with
  | nil => intro p _; rfl
  | cons e h ih =>
    intro p
    have k := ih p
    simp only [st]
    generalize st h = s at k ⊢
    have tk : ∀ x q, takes s x q p = none → s.owner p = none := by
      intro x q o; unfold takes at o; split at o
      · cases o
      · exact o
    cases e with
    | use x q => exact fun o => k (tk x q o)
    | meantime x q ok => exact k
    | stop x y => exact k
    | leave x q =>
      intro o
      simp only [step] at o ⊢
      split
      · rfl
      · next n =>
        split at o
        · next c => obtain ⟨rfl, _, w⟩ := c; exact absurd ⟨rfl, Or.inr w⟩ n
        · exact k o
    | answer x q =>
      intro o
      simp only [step] at o ⊢
      cases d : debtor s x q with
      | none => simp [d] at o ⊢; exact k (tk x q o)
      | some b =>
        simp [d] at o ⊢
        have ne : p ≠ q := by
          rintro rfl
          simp [debtor, o] at d
        split
        · simp [k o]
        · simp [ne, k o]

/-- **Only leaving, and the first use of an open place, move title.** -/
theorem title_moves (s : St R P) (e : Ev R P) (q : P) (m : (step s e).owner q ≠ s.owner q) :
    (∃ x, e = .leave x q ∧ s.owner q = some x) ∨ (s.owner q = none ∧ wrongs s e = none ∧ (step s e).owner q = some e.doer) := by
  have tk : ∀ x p, takes s x p q ≠ s.owner q → s.owner q = none ∧ victim s x p = none ∧ takes s x p q = some x := by
    intro x p m
    unfold takes at m ⊢
    split at m
    · next c => obtain ⟨rfl, a, b⟩ := c; simp [a, b]
    · exact absurd rfl m
  cases e with
  | use x p => right; simpa [step, wrongs, Ev.doer] using tk x p m
  | meantime x p ok => exact absurd rfl m
  | answer x p =>
    right
    simp only [step] at m ⊢
    split at m
    · exact absurd rfl m
    · next c => simpa [wrongs, Ev.doer, c] using tk x p m
  | leave x p =>
    left
    simp only [step] at m
    split at m
    · next c => obtain ⟨rfl, _, o⟩ := c; exact ⟨x, rfl, o⟩
    · exact absurd rfl m
  | stop x y => exact absurd rfl m

/-! ### Claims -/

def wronged (v x : R) : List (Ev R P) → Nat
  | [] => 0
  | e :: h => wronged v x h + adds (st h) e v x

def answered (v x : R) : List (Ev R P) → Nat
  | [] => 0
  | e :: h => answered v x h + pays (st h) e v x

omit [DecidableEq P] in
theorem pays_le (s : St R P) (e : Ev R P) (v x : R) : pays s e v x ≤ s.due v x := by
  unfold pays
  cases e with
  | answer y p =>
    simp only; split
    · next c =>
      obtain ⟨rfl, d⟩ := c
      unfold debtor at d
      split at d
      · split at d
        · next k => cases d; exact k.2.1
        · cases d
      · cases d
    · exact Nat.zero_le _
  | _ => exact Nat.zero_le _

/-- **The books balance**: what is owed and what was answered make up what was wronged. -/
theorem books (v x : R) : ∀ h : List (Ev R P), (st h).due v x + answered v x h = wronged v x h := by
  intro h
  induction h with
  | nil => rfl
  | cons e h ih =>
    have := pays_le (st h) e v x
    simp only [st, step, answered, wronged]
    omega

theorem never_more (v x : R) (h : List (Ev R P)) : answered v x h ≤ wronged v x h := by have := books v x h; omega

/-- **Once a creditor has begun, the debtor gives way**: its own use would wrong the creditor. -/
theorem debtor_waits (s : St R P) (x o : R) (p : P) (d : debtor s x p = some o) (more : s.due x o ≠ 1) :
    (step s (.answer x p)).turn p = some x ∧ (o ≠ x → wrongs (step s (.answer x p)) (.use o p) = some x) := by
  have t : (step s (.answer x p)).turn p = some x := by simp [step, d, more]
  refine ⟨t, fun ne => ?_⟩
  simp only [wrongs, victim, t]
  rw [ite_eq_right (Ne.symm ne)]

/-- **And has its place back when the claim is used up.** -/
theorem back_again (s : St R P) (x o : R) (p : P) (d : debtor s x p = some o) (last : s.due x o = 1) :
    (step s (.answer x p)).owner p = some o ∧ wrongs (step s (.answer x p)) (.use o p) = none := by
  have k : s.owner p = some o ∧ (s.turn p = none ∨ s.turn p = some x) := by
    unfold debtor at d
    split at d
    · next q e =>
      split at d
      · next c => cases d; exact ⟨e, c.2.2⟩
      · cases d
    · cases d
  have ow : (step s (.answer x p)).owner p = some o := by simp [step, d, k.1]
  have t : (step s (.answer x p)).turn p = none := by
    rcases k.2 with q | q <;> simp [step, d, last, k.1, q]
  exact ⟨ow, by simp [wrongs, victim, t, ow]⟩

/-! ### Force, and use in the meantime -/

/-- **Whoever does a wrong may be stopped by anyone.** -/
theorem j_enforce (s : St R P) (e : Ev R P) (w : (wrongs s e).isSome = true) (z : R) : wrongs (step s e) (.stop z e.doer) = none := by
  have b : (step s e).bad e.doer = (wrongs s e).isSome := by simp only [step, ite_true]
  change (if (step s e).bad e.doer = true then none else some e.doer) = none
  rw [b, w]; rfl

/-- **Whoever's last act was right may not be**: an owner, a creditor, a visitor or a defender. -/
theorem right_safe (s : St R P) (e : Ev R P) (w : wrongs s e = none) (z : R) : wrongs (step s e) (.stop z e.doer) = some e.doer := by
  have b : (step s e).bad e.doer = (wrongs s e).isSome := by simp only [step, ite_true]
  change (if (step s e).bad e.doer = true then none else some e.doer) = some e.doer
  rw [b, w]; rfl

theorem meantime_idle (s : St R P) (x : R) (p : P) : (step s (.meantime x p true)).owner = s.owner ∧ (step s (.meantime x p true)).turn = s.turn ∧
    ∀ v z, (step s (.meantime x p true)).due v z = s.due v z := by
  refine ⟨rfl, rfl, fun v z => ?_⟩
  simp [step, adds, pays, wrongs]

/-- `1` and `2` each take a place; `2` uses `1`'s twice and is stopped by `3`; `1` answers in `2`'s place twice, `2` waiting; `3` crosses `1`'s place meanwhile. Oldest first. -/
def story : List (Ev Nat Nat) := [.use 1 10, .use 2 20, .use 2 10, .stop 3 2, .use 2 10, .answer 1 20, .use 2 20, .meantime 3 10 true, .answer 1 20, .answer 1 20, .use 2 20]

/-- The verdicts, oldest first: whom each event wronged. -/
def verdicts (s : St Nat Nat) : List (Ev Nat Nat) → List (Option Nat)
  | [] => []
  | e :: l => wrongs s e :: verdicts (step s e) l

theorem story_told : verdicts start story = [none, none, some 1, none, some 1, none, some 1, none, none, none, none] := by decide

end AE.Union

/-! ## Necessity adopted, with doubt (#118)

Of the two readings #116 left, the author adopted necessity (22 December): R29 now says that an act doesn't shield what must be taken to stop it. A defender rarely knows what that is, so necessity is joined here with the mixed reading of
R28 (#105): the least of what is known to stop the act, and where nothing is known to, the least of what might. `K` holds the situations others couldn't rule out at the time.
* What is permitted is force *up to* that (`Allowed`): a defender may always take less, and so may try something gentler first (`try_less`). Read as permitting only the least sure force, #105 would have refused that.
* No victim is left undefended if anything available might work (`never_helpless`), and where something is sure to, so is what is permitted in full (`sure_stops`).
* *Doubt widens.* Where one arm might be enough and might not, both may be taken, though in fact one would have done; once it is known that one is enough, not both (`doubt_widens`, `known_narrows`). So force is judged by what could be told at
  the time, and what looks excessive afterwards needn't be a wrong; what was known to be more than needed is.
* It stays within the act (`mixed_confined`), so the act's degree is a ceiling and no longer an entitlement. -/

namespace AE.Shield

open AE.Interests (Sub)

variable {I W : Type}

/-- Available, does the job `S`, and nothing available that does it takes less. -/
def LeastFor (avail : List (I → Prop)) (S : (I → Prop) → Prop) (hit : I → Prop) : Prop :=
  hit ∈ avail ∧ S hit ∧ ∀ t ∈ avail, S t → Sub t hit → Sub hit t

theorem need_is_least (avail ways : List (I → Prop)) (hit : I → Prop) : Need avail ways hit ↔ LeastFor avail (Stops ways) hit := Iff.rfl

theorem least_for (avail : List (I → Prop)) (S : (I → Prop) → Prop) (t : I → Prop) (m : t ∈ avail) (s : S t) : ∃ hit, LeastFor avail S hit := by
  classical
  have e : avail.filter (fun u => decide (S u)) ≠ [] := List.ne_nil_of_mem (List.mem_filter.2 ⟨m, by simpa using s⟩)
  obtain ⟨u, k, l⟩ := least_exists _ e
  have k' := List.mem_filter.1 k
  exact ⟨u, k'.1, by simpa using k'.2, fun v q r => l v (List.mem_filter.2 ⟨q, by simpa using r⟩)⟩

/-- It stops the act in every situation that can't be ruled out; it does in some. -/
def Sure (stops : W → (I → Prop) → Prop) (K : W → Prop) (t : I → Prop) : Prop := ∀ w, K w → stops w t
def Might (stops : W → (I → Prop) → Prop) (K : W → Prop) (t : I → Prop) : Prop := ∃ w, K w ∧ stops w t

def Mixed (avail : List (I → Prop)) (stops : W → (I → Prop) → Prop) (K : W → Prop) (hit : I → Prop) : Prop :=
  ((∃ t ∈ avail, Sure stops K t) ∧ LeastFor avail (Sure stops K) hit) ∨ ((¬ ∃ t ∈ avail, Sure stops K t) ∧ LeastFor avail (Might stops K) hit)

/-- **Force up to what is necessary**, as far as can be told. -/
def Allowed (avail : List (I → Prop)) (stops : W → (I → Prop) → Prop) (K : W → Prop) (hit : I → Prop) : Prop := ∃ n, Mixed avail stops K n ∧ Sub hit n

/-- **Less is always allowed**, so a defender may try something gentler first. -/
theorem try_less (avail : List (I → Prop)) (stops : W → (I → Prop) → Prop) (K : W → Prop) (hit less : I → Prop) (a : Allowed avail stops K hit) (l : Sub less hit) :
    Allowed avail stops K less := by
  obtain ⟨n, m, s⟩ := a
  exact ⟨n, m, fun i h => s i (l i h)⟩

/-- **No victim is left undefended** if anything available might stop the act. -/
theorem never_helpless (avail : List (I → Prop)) (stops : W → (I → Prop) → Prop) (K : W → Prop) (t : I → Prop) (m : t ∈ avail) (s : Might stops K t) :
    ∃ hit, Mixed avail stops K hit ∧ Allowed avail stops K hit := by
  by_cases e : ∃ t ∈ avail, Sure stops K t
  · obtain ⟨u, k, q⟩ := e
    obtain ⟨hit, l⟩ := least_for avail _ u k q
    have x : Mixed avail stops K hit := Or.inl ⟨⟨u, k, q⟩, l⟩
    exact ⟨hit, x, hit, x, fun _ h => h⟩
  · obtain ⟨hit, l⟩ := least_for avail _ t m s
    have x : Mixed avail stops K hit := Or.inr ⟨e, l⟩
    exact ⟨hit, x, hit, x, fun _ h => h⟩

/-- Where something is sure to stop it, what is permitted in full is too. -/
theorem sure_stops (avail : List (I → Prop)) (stops : W → (I → Prop) → Prop) (K : W → Prop) (e : ∃ t ∈ avail, Sure stops K t) (hit : I → Prop)
    (x : Mixed avail stops K hit) : Sure stops K hit := by
  rcases x with x | x
  · exact x.2.2.1
  · exact absurd e x.1

/-- **It stays within the act**, where any force can be cut down to what it takes of the act and stops it as well. -/
theorem mixed_confined (act : I → Prop) (avail : List (I → Prop)) (stops : W → (I → Prop) → Prop) (K : W → Prop) (cut : ∀ t ∈ avail, (fun i => t i ∧ act i) ∈ avail)
    (same : ∀ w t, stops w t → stops w fun i => t i ∧ act i) (hit : I → Prop) (a : Allowed avail stops K hit) : Wide act hit := by
  obtain ⟨n, x, s⟩ := a
  intro i h
  have sub : Sub (fun i => n i ∧ act i) n := fun _ q => q.1
  rcases x with ⟨_, m, q, l⟩ | ⟨_, m, ⟨w, k, q⟩, l⟩
  · exact (l _ (cut n m) (fun w k => same w n (q w k)) sub i (s i h)).2
  · exact (l _ (cut n m) ⟨w, k, same w n q⟩ sub i (s i h)).2

/-! ### Two arms: in the situation `true` holding the first is enough, in `false` it takes both. -/

def one : Bool → Prop := fun b => b = true
def both : Bool → Prop := fun _ => True
def arms (w : Bool) (t : Bool → Prop) : Prop := t true ∧ (w = false → t false)

/-- **In doubt both may be taken**, though as things are one would have done. -/
theorem doubt_widens : Allowed [one, both] arms (fun _ => True) both ∧ arms true one := by
  have s : Sure arms (fun _ => True) both := fun _ _ => ⟨trivial, fun _ => trivial⟩
  refine ⟨⟨both, Or.inl ⟨⟨both, by simp, s⟩, by simp, s, fun t m q _ => ?_⟩, fun _ h => h⟩, rfl, fun e => by cases e⟩
  rcases List.mem_cons.1 m with rfl | m
  · have := (q false trivial).2 rfl; cases this
  · rw [List.mem_singleton.1 m]; exact fun _ h => h

/-- **Once it is known that one is enough, not both.** -/
theorem known_narrows : Allowed [one, both] arms (fun w => w = true) one ∧ ¬ Allowed [one, both] arms (fun w => w = true) both := by
  have s : Sure arms (fun w => w = true) one := fun w e => ⟨rfl, fun f => by rw [e] at f; cases f⟩
  have only : ∀ n, Mixed [one, both] arms (fun w => w = true) n → Sub n one := by
    intro n x
    rcases x with ⟨_, _, q, l⟩ | ⟨e, _⟩
    · exact l one (by simp) s fun i h => by rw [show i = true from h]; exact (q true rfl).1
    · exact absurd ⟨one, by simp, s⟩ e
  refine ⟨⟨one, Or.inl ⟨⟨one, by simp, s⟩, by simp, s, fun t _ q _ i h => by rw [show i = true from h]; exact (q true rfl).1⟩, fun _ h => h⟩, ?_⟩
  rintro ⟨n, x, sub⟩
  have := only n x false (sub false trivial)
  cases this

end AE.Shield

/-! ## Harm to a body (#119)

#115 says what is owed for goods. A body can't be given back or handed over, so what answers a harm to one?
* *Not the wrongdoer's body.* What answers the lost use of a thing is a like use for as long; the like use of a body is another's body. Once the act is over any force on that takes what the wrongdoer's dialogue uses, so it fails, an eye for an eye and forced service alike
  (`no_body_answer`). What is left is goods, if liability (R7″) is read to cover harm to a body as well as a destroyed good.
* *What can be told.* A harm takes some functions (sight, walking, a month's work). A remedy costs so much and gives some of them back or stands in for them: treatment, a device, hired help. Owed is the cost of the cheapest remedy that gives back whatever can be given back
  (`Owed`): one amount (`owed_unique`), there whenever such a remedy is (`owed_exists`), and no less for a worse harm (`worse_no_less`).
* *What can't.* A function nothing gives back adds nothing (`beyond_repair`), and where nothing can be given back nothing is owed in goods (`nothing_helps`). Nor is pain or loss of life priced: if others can't rule out that a harm was worth nothing in goods, no amount is certain (`no_price`). That is
  the hardest consequence of owing only what is certain, and it is reported as such.
* *Excessive force.* Force within what was permitted owes nothing (`allowed_owes_nothing`), also where less would have done and that couldn't be told (`doubt_owes_nothing`). Beyond every permitted force the defender has done a wrong, and owes for the functions lost by that alone
  (`known_excess`). The attacker keeps this claim, and owes for its own act as before. -/

namespace AE.Injury

open AE.Interests (Sub Except)
open AE.Shield (Allowed Mixed one both arms)

/-- **No late answer may be taken from the wrongdoer's body.** -/
theorem no_body_answer {I : Type} (hit : I → Prop) (i : I) (h : hit i) : ¬ Except (fun _ => False) (fun _ => True) hit :=
  (AE.Interests.late_refuted (fun _ => True) hit i h trivial).2

variable {F : Type}

structure Remedy (F : Type) where
  cost : Nat
  gives : F → Prop

/-- It gives back whatever was lost and can be given back. -/
def Full (lost : F → Prop) (avail : List (Remedy F)) (r : Remedy F) : Prop := ∀ f, lost f → (∃ t ∈ avail, t.gives f) → r.gives f

/-- The cost of the cheapest full remedy. -/
def Owed (lost : F → Prop) (avail : List (Remedy F)) (n : Nat) : Prop :=
  (∃ r ∈ avail, Full lost avail r ∧ r.cost = n) ∧ ∀ t ∈ avail, Full lost avail t → n ≤ t.cost

theorem owed_unique (lost : F → Prop) (avail : List (Remedy F)) (m n : Nat) (a : Owed lost avail m) (b : Owed lost avail n) : m = n := by
  obtain ⟨⟨r, rm, rf, rc⟩, ra⟩ := a
  obtain ⟨⟨t, tm, tf, tc⟩, ta⟩ := b
  have := ra t tm tf; have := ta r rm rf
  omega

/-- **There is an amount owed wherever some remedy gives back all that can be.** -/
theorem owed_exists (lost : F → Prop) (avail : List (Remedy F)) (r : Remedy F) (m : r ∈ avail) (f : Full lost avail r) : ∃ n, Owed lost avail n := by
  suffices h : ∀ k (r : Remedy F), r ∈ avail → Full lost avail r → r.cost ≤ k → ∃ n, Owed lost avail n from h r.cost r m f (Nat.le_refl _)
  intro k
  induction k with
  | zero => exact fun r m f c => ⟨r.cost, ⟨r, m, f, rfl⟩, fun t _ _ => by omega⟩
  | succ k ih =>
    intro r m f c
    by_cases e : ∃ t ∈ avail, Full lost avail t ∧ t.cost < r.cost
    · obtain ⟨t, tm, tf, l⟩ := e
      exact ih t tm tf (by omega)
    · exact ⟨r.cost, ⟨r, m, f, rfl⟩, fun t tm tf => Nat.le_of_not_lt fun l => e ⟨t, tm, tf, l⟩⟩

/-- **A worse harm is owed no less.** -/
theorem worse_no_less (lost more : F → Prop) (w : ∀ f, lost f → more f) (avail : List (Remedy F)) (m n : Nat) (a : Owed lost avail m) (b : Owed more avail n) : m ≤ n := by
  obtain ⟨⟨t, tm, tf, rfl⟩, _⟩ := b
  exact a.2 t tm fun f l e => tf f (w f l) e

/-- **What nothing gives back adds nothing to what is owed.** -/
theorem beyond_repair (lost : F → Prop) (avail : List (Remedy F)) (g : F) (none : ∀ t ∈ avail, ¬ t.gives g) (n : Nat) :
    Owed (fun f => lost f ∨ f = g) avail n ↔ Owed lost avail n := by
  have e : ∀ r, Full (fun f => lost f ∨ f = g) avail r ↔ Full lost avail r := by
    intro r
    constructor
    · exact fun h f l t => h f (Or.inl l) t
    · intro h f l t
      rcases l with l | rfl
      · exact h f l t
      · obtain ⟨t, m, k⟩ := t; exact absurd k (none t m)
  simp only [Owed, e]

/-- Where nothing helps, doing nothing is a full remedy, and nothing is owed in goods. -/
theorem nothing_helps (lost : F → Prop) : Owed lost [⟨0, fun _ => False⟩] 0 :=
  ⟨⟨_, List.mem_singleton.2 rfl, fun f _ ⟨t, m, k⟩ => by rw [List.mem_singleton.1 m] at k; exact k, rfl⟩, fun _ _ _ => Nat.zero_le _⟩

/-- **No certain price**: if others can't rule out that a harm was worth nothing in goods, no amount is sure not to be a surcharge. -/
theorem no_price {W : Type} (worth : W → Nat) (possible : W → Prop) (w : W) (p : possible w) (z : worth w = 0) (x : Nat) :
    AE.Damage.NoSurcharge worth possible x ↔ x = 0 := by
  rw [AE.Damage.certain worth possible w p (fun v _ => by rw [z]; exact Nat.zero_le _) x, z]
  exact Nat.le_zero

/-! ### Excessive force -/

variable {I W : Type}

/-- What a force took that no permitted force would have. -/
def Excess (avail : List (I → Prop)) (stops : W → (I → Prop) → Prop) (K : W → Prop) (hit : I → Prop) : I → Prop :=
  fun i => hit i ∧ ∀ n, Allowed avail stops K n → ¬ n i

/-- **Permitted force owes nothing.** -/
theorem allowed_owes_nothing (avail : List (I → Prop)) (stops : W → (I → Prop) → Prop) (K : W → Prop) (hit : I → Prop) (a : Allowed avail stops K hit) (i : I) :
    ¬ Excess avail stops K hit i := fun e => e.2 hit a e.1

/-- Also where one arm would have done and that couldn't be told. -/
theorem doubt_owes_nothing (i : Bool) : ¬ Excess [one, both] arms (fun _ => True) both i := allowed_owes_nothing _ _ _ _ AE.Shield.doubt_widens.1 i

/-- **Known excess is owed for, and only the excess**: the second arm, not the first. -/
theorem known_excess (i : Bool) : Excess [one, both] arms (fun w => w = true) both i ↔ i = false := by
  constructor
  · intro e
    cases i with
    | false => rfl
    | true => exact absurd rfl (e.2 one AE.Shield.known_narrows.1)
  · rintro rfl
    refine ⟨trivial, fun n a k => AE.Shield.known_narrows.2 ?_⟩
    obtain ⟨m, x, s⟩ := a
    refine ⟨m, x, fun j _ => ?_⟩
    cases j with
    | false => exact s false k
    | true =>
      rcases x with ⟨_, _, q, _⟩ | ⟨_, _, ⟨w, _, q⟩, _⟩
      · exact (q true rfl).1
      · exact q.1

end AE.Injury

/-! ## Arbitration and insurance (#120)

Without consent only the certain loss may be taken (#115). The author's reasons were that arbitration and insurance take care of the rest, and that insurers would reward sparing force (#118). Here those are tested. Courses, their losses and what others can rule out are as in #115;
`c` is the certain loss.
*Arbitration.* The wrongdoer hands `d` to the arbiter, who passes on as much as the verdict says and gives back the rest; a promise to pay wouldn't bind (#18, #20).
* It never takes more than was handed over (`within_deposit`). A verdict that finds the course pays exactly the loss, if the deposit covers the doubt (`true_verdict`). But a verdict can turn only on what is shown, and it is exact in every course only if what is shown settles the loss
  (`exact_iff_shown`).
* The verdict alone never gives a wrongdoer a reason to agree: it pays `c` either way and perhaps more (`never_cheaper`). It has one if closing the matter is worth something to it, for instance because others, as they may, won't deal with it while the matter is open. Then it will hand over any deposit up to that
  worth and no more (`agrees_upto`), so a victim can count on being made whole exactly where that worth covers the doubt (`whole_iff`). Under the opposite rule, the most first and a refund by verdict, it is the victim that never gains (`refund_never_gains`): the rules differ in who needs whose consent.
*Insurance.* A sum agreed beforehand needs no finding of the loss.
* With it the victim is whole in every course exactly when the sum covers the doubt (`agreed_sum`), and the insurer, taking over the claim, may take from the wrongdoer the certain loss and no more (`insurer_recovers`).
* *Sparing force.* An insurer that pays for its client's wrongs saves by its client's not using force known to be excessive, and any part of the saving can be shared (`share_saving`). In doubt it doesn't: permitted force owes nothing (#119), and a gentler try may fail, so gentleness costs it and saves it nothing
  (`doubt_no_reward`). There it takes a bargain with whoever would bear the attacker's harm, and there is one exactly when the harm spared is worth at least the added risk (`bargain_iff`).
So the economic argument holds for known excess, and for doubt only by such a bargain. -/

namespace AE.Settle

variable {W : Type}

/-- What the arbiter passes on: the verdict, as far as the deposit goes. -/
def passed (verdict deposit : Nat) : Nat := min verdict deposit

theorem within_deposit (c v d : Nat) : c + passed v d ≤ c + d := Nat.add_le_add_left (Nat.min_le_right _ _) _

/-- **A verdict that finds the course pays exactly the loss**, if the deposit covers the doubt. -/
theorem true_verdict (lost : W → Nat) (possible : W → Prop) (c d : Nat) (least : ∀ w, possible w → c ≤ lost w) (enough : ∀ w, possible w → lost w ≤ c + d) (w : W) (p : possible w) :
    c + passed (lost w - c) d = lost w := by
  have := least w p; have := enough w p
  unfold passed; omega

/-- **A verdict can be exact in every course only if what is shown settles the loss.** -/
theorem exact_iff_shown {O : Type} (lost : W → Nat) (possible : W → Prop) (shown : W → O) :
    (∃ verdict : O → Nat, ∀ w, possible w → verdict (shown w) = lost w) ↔ ∀ v w, possible v → possible w → shown v = shown w → lost v = lost w := by
  classical
  constructor
  · rintro ⟨f, e⟩ v w p q s
    rw [← e v p, ← e w q, s]
  · intro e
    refine ⟨fun o => if h : ∃ w, possible w ∧ shown w = o then lost h.choose else 0, fun w p => ?_⟩
    have h : ∃ v, possible v ∧ shown v = shown w := ⟨w, p, rfl⟩
    simp only [dite_eq_left h]
    exact e _ _ h.choose_spec.1 p h.choose_spec.2

/-- **The verdict alone gives a wrongdoer no reason to agree.** -/
theorem never_cheaper (c v d : Nat) : c ≤ c + passed v d := Nat.le_add_right _ _

/-- It agrees to a deposit if, whatever the verdict, it does no worse than with the matter left open at a cost of `worth`. -/
def Agrees (c worth d : Nat) : Prop := ∀ v, c + passed v d ≤ c + worth

/-- **So it hands over what closing the matter is worth to it, and no more.** -/
theorem agrees_upto (c worth d : Nat) : Agrees c worth d ↔ d ≤ worth := by
  constructor
  · intro a; have := a d; simp only [passed, Nat.min_self] at this; omega
  · intro l v; have := Nat.min_le_right v d; unfold passed; omega

/-- **The victim can count on being whole exactly where that worth covers the doubt.** -/
theorem whole_iff (lost : W → Nat) (possible : W → Prop) (c worth : Nat) :
    (∃ d, Agrees c worth d ∧ ∀ w, possible w → lost w ≤ c + d) ↔ ∀ w, possible w → lost w ≤ c + worth := by
  constructor
  · rintro ⟨d, a, e⟩ w p
    have := (agrees_upto c worth d).1 a; have := e w p
    omega
  · intro e; exact ⟨worth, (agrees_upto c worth worth).2 (Nat.le_refl _), e⟩

/-- Under the opposite rule the victim has the most first, and a verdict can only give some of it back. -/
theorem refund_never_gains (most refund : Nat) : most - refund ≤ most := Nat.sub_le _ _

/-! ### Insurance -/

/-- **A sum agreed beforehand makes the victim whole in every course exactly when it covers the doubt.** -/
theorem agreed_sum (lost : W → Nat) (possible : W → Prop) (c s : Nat) : AE.Damage.MakesWhole lost possible (c + s) ↔ ∀ w, possible w → lost w - c ≤ s := by
  constructor
  · intro m w p; have := m w p; omega
  · intro e w p; have := e w p; omega

/-- **The insurer may take from the wrongdoer the certain loss, and no more**, whatever it paid. -/
theorem insurer_recovers (lost : W → Nat) (possible : W → Prop) (w : W) (p : possible w) (least : ∀ v, possible v → lost w ≤ lost v) (paid x : Nat)
    (within : x ≤ paid) (fair : AE.Damage.NoSurcharge lost possible x) : x ≤ min paid (lost w) :=
  Nat.le_min.2 ⟨within, (AE.Damage.certain lost possible w p least x).1 fair⟩

/-- What a client's force costs its insurer: what is owed for excess, and the client's own loss if the attack goes on. -/
def costs (excess failure : Nat) : Nat := excess + failure

/-- **Where excess is owed for, sparing it saves something to share**: client and insurer can both gain exactly when more than one unit is saved. -/
theorem share_saving (owed : Nat) : (∃ reward, 0 < reward ∧ costs 0 0 + reward < costs owed 0) ↔ 1 < owed := by
  unfold costs
  exact ⟨fun ⟨r, a, b⟩ => by omega, fun h => ⟨1, by omega, by omega⟩⟩

/-- **In doubt it doesn't**: permitted force owes nothing, so a gentler try that may fail is never cheaper for the defender's insurer. -/
theorem doubt_no_reward (risk : Nat) : costs 0 0 ≤ costs 0 risk ∧ ¬ ∃ reward, 0 < reward ∧ costs 0 risk + reward ≤ costs 0 0 := by
  unfold costs
  exact ⟨by omega, fun ⟨r, a, b⟩ => by omega⟩

/-- **A bargain with whoever bears the attacker's harm** makes up for the risk exactly when the harm spared is at least as great. -/
theorem bargain_iff (spared risk : Nat) : (∃ pay, costs 0 risk ≤ pay ∧ pay ≤ spared) ↔ risk ≤ spared := by
  unfold costs
  exact ⟨fun ⟨p, a, b⟩ => by omega, fun h => ⟨risk, by omega, h⟩⟩

end AE.Settle

/-! ## What may be done to a killer (#121)

The kernel used to remove a proven killer for good, in the round after the kill. Under necessity (#118) that needs removal to be what stops an act still going on.
* If something sure to stop the act takes less, more isn't permitted (`more_excluded`). The kernel itself has units disabled for a round to stop an armed one, so against a kill it can stop that way removal is excluded (`removal_excluded`).
* Removal is permitted as a last resort: where it is sure and nothing sure takes less (`last_resort`), or where nothing is sure and nothing that might do takes less (`last_resort_doubt`).
* Once the act is over, taking nothing stops it, and nothing is permitted, holding included (`over_nothing`). So holding a killer for longer is restraint after the act, which needs the exemption until settlement (R7‴), and removing it afterwards the lasting one (R7′).
An agreement beforehand can pass goods but not this: a promise doesn't bind, and a body is never let go (R5, #8, #18). -/

namespace AE.Shield

open AE.Interests (Sub)

variable {I W : Type}

/-- **More than something sure is not permitted.** -/
theorem more_excluded (avail : List (I → Prop)) (stops : W → (I → Prop) → Prop) (K : W → Prop) (less more : I → Prop) (m : less ∈ avail) (s : Sure stops K less)
    (sub : Sub less more) (n : ¬ Sub more less) : ¬ Allowed avail stops K more := by
  rintro ⟨u, x, l⟩
  rcases x with ⟨_, _, _, least⟩ | ⟨e, _⟩
  · exact n fun i h => least less m s (fun j k => l j (sub j k)) i (l i h)
  · exact e ⟨less, m, s⟩

/-- **Removal as a last resort**: it is sure, and nothing sure takes less. -/
theorem last_resort (avail : List (I → Prop)) (stops : W → (I → Prop) → Prop) (K : W → Prop) (hit : I → Prop) (m : hit ∈ avail) (s : Sure stops K hit)
    (none : ∀ t ∈ avail, Sure stops K t → Sub t hit → Sub hit t) : Allowed avail stops K hit := ⟨hit, Or.inl ⟨⟨hit, m, s⟩, m, s, none⟩, fun _ h => h⟩

theorem last_resort_doubt (avail : List (I → Prop)) (stops : W → (I → Prop) → Prop) (K : W → Prop) (hit : I → Prop) (m : hit ∈ avail) (s : Might stops K hit)
    (unsure : ¬ ∃ t ∈ avail, Sure stops K t) (none : ∀ t ∈ avail, Might stops K t → Sub t hit → Sub hit t) : Allowed avail stops K hit :=
  ⟨hit, Or.inr ⟨unsure, m, s, none⟩, fun _ h => h⟩

/-- **Once the act is over nothing is permitted**: taking nothing is enough. -/
theorem over_nothing (avail : List (I → Prop)) (stops : W → (I → Prop) → Prop) (K : W → Prop) (m : (fun _ => False) ∈ avail) (over : Sure stops K fun _ => False)
    (hit : I → Prop) (a : Allowed avail stops K hit) (i : I) : ¬ hit i := by
  intro h
  exact more_excluded avail stops K _ hit m over (fun _ f => f.elim) (fun s => s i h) a

/-! ### The kernel's two answers: `true` is acting this round, `false` everything after it. -/

def disable : Bool → Prop := fun b => b = true
def remove : Bool → Prop := fun _ => True

/-- **Where disabling stops the act, removal is excluded.** -/
theorem removal_excluded (stops : W → (Bool → Prop) → Prop) (K : W → Prop) (s : Sure stops K disable) : ¬ Allowed [disable, remove] stops K remove :=
  more_excluded _ stops K disable remove (by simp) s (fun _ _ => trivial) fun f => by have := f false trivial; cases this

end AE.Shield

/-! ## The combined model, extended (#122)

#117 has single owners, creditors who collect for themselves, and force that is either right or wrong. Here one history also has co-owners (#88, #108), loans (#82), acting for another by its leave (#114), force
beyond what was known to be needed and the harm it does (#118, #119), and places nobody can own, the open room (#62). A claim is held by a group, whoever owned the thing together when it was wronged, and one robot collects for a group if each other member gave it leave.
* *Nothing old changes*: on #117's events it gives the same verdicts and the same books (`old_verdicts`, `old_books`).
* After every history: nobody owns a common place and using it wrongs nobody (`common_open`); only leaving, the first use of an open place, and an admission every owner signed move title (`f_title_moves`); what is owed is what was wrongly done less what was answered (`f_books`).
* A wrongdoer may be stopped by anyone (`f_enforce`), one whose last act was right may not (`f_right_safe`), and excess is a wrong to the one it hits, a wrongdoer or not, and owed for by its size; what the wrongdoer owes stands (`f_excess`).
* Whoever collects without the leave of the one it is for does a wrong (`no_leave_wrong`).
* *What putting them together shows*: a debtor can shut its creditor out by lending the place, or by taking in a partner, since neither the borrower nor the partner owes anything (`lend_evades`, `admit_evades`). Nothing in the premises so far says whether a debtor may. -/

namespace AE.Full

variable {R P : Type} [DecidableEq R] [DecidableEq P]

inductive Ev (R P : Type) where
  | use (x : R) (p : P)
  | meantime (x : R) (p : P) (ok : Bool)
  /-- `x` uses `p` on account of what is owed to `g` -/
  | answer (x : R) (g : List R) (p : P)
  | leave (x : R) (p : P)
  /-- the owners in `signed` take in `y` -/
  | admit (x : R) (signed : List R) (y : R) (p : P)
  | lend (x y : R) (p : P)
  | fetch (x : R) (p : P)
  /-- force by `x` on `y`, `over` of it known to be more than needed -/
  | stop (x y : R) (over : Nat)
  /-- `x` lets `z` collect for it, or no longer -/
  | allow (x z : R) (yes : Bool)

structure St (R P : Type) where
  common : P → Bool
  owners : P → List R
  guest : P → Option R
  turn : P → Option (List R)
  due : List R → R → Nat
  leaves : R → R → Bool
  bad : R → Bool

def Ev.doer : Ev R P → R
  | .use x _ => x
  | .meantime x _ _ => x
  | .answer x _ _ => x
  | .leave x _ => x
  | .admit x _ _ _ => x
  | .lend x _ _ => x
  | .fetch x _ => x
  | .stop x _ _ => x
  | .allow x _ _ => x

/-- Whom `x`'s use of `p` in its own right would wrong, apart from creditors. -/
def base (s : St R P) (x : R) (p : P) : Option (List R) :=
  if s.guest p = some x ∨ s.owners p = [] then none
  else if x ∈ s.owners p then (s.guest p).map fun z => [z] else some (s.owners p)

def victims (s : St R P) (x : R) (p : P) : Option (List R) :=
  if s.common p = true then none else match s.turn p with
  | some g => if x ∈ g then base s x p else some g
  | none => base s x p

/-- The debtor whose place `p` is, if `x` may use it on account for `g`. -/
def debtor (s : St R P) (x : R) (g : List R) (p : P) : Option R := match s.owners p with
  | [o] => if s.common p = false ∧ s.guest p = none ∧ g ≠ [] ∧ o ∉ g ∧ 0 < s.due g o ∧ (s.turn p = none ∨ s.turn p = some g) ∧ ∀ m ∈ g, m = x ∨ s.leaves m x = true then some o else none
  | _ => none

def wrongs (s : St R P) : Ev R P → Option (List R)
  | .use x p => victims s x p
  | .meantime x p ok => if ok then none else victims s x p
  | .answer x g p => if (debtor s x g p).isSome then none else victims s x p
  | .stop _ y over => if s.bad y = true ∧ over = 0 then none else some [y]
  | _ => none

/-- How much a wrong comes to: a round of use, or the harm done by excess force. -/
def size : Ev R P → Nat
  | .stop _ _ over => over
  | _ => 1

def adds (s : St R P) (e : Ev R P) (g : List R) (x : R) : Nat := if wrongs s e = some g ∧ e.doer = x then size e else 0

def pays (s : St R P) (e : Ev R P) (g : List R) (x : R) : Nat := match e with
  | .answer y k p => if k = g ∧ debtor s y k p = some x then 1 else 0
  | _ => 0

def takes (s : St R P) (x : R) (p : P) : P → List R := fun q => if q = p ∧ s.common p = false ∧ s.owners p = [] ∧ victims s x p = none then [x] else s.owners q

/-- `x` is on `p` as a creditor. -/
def onAccount (s : St R P) (x : R) (p : P) : Bool := match s.turn p with
  | some g => decide (x ∈ g)
  | none => false

def signedBy (s : St R P) (signed : List R) (y : R) (p : P) : Prop := s.owners p ≠ [] ∧ (∀ o ∈ s.owners p, o ∈ signed) ∧ y ∉ s.owners p ∧ s.guest p = none ∧ s.turn p = none

instance (s : St R P) (signed : List R) (y : R) (p : P) : Decidable (signedBy s signed y p) := by unfold signedBy; infer_instance

def step (s : St R P) (e : Ev R P) : St R P where
  common := s.common
  owners := match e with
    | .use x p => takes s x p
    | .answer x g p => if (debtor s x g p).isSome then s.owners else takes s x p
    | .leave x p => fun q => if q = p ∧ onAccount s x p = false ∧ s.guest p ≠ some x then (s.owners q).filter (fun o => o ≠ x) else s.owners q
    | .admit _ signed y p => fun q => if q = p ∧ signedBy s signed y p then y :: s.owners q else s.owners q
    | _ => s.owners
  guest := match e with
    | .lend x y p => fun q => if q = p ∧ s.owners p = [x] ∧ y ≠ x ∧ s.turn p = none ∧ s.guest p = none then some y else s.guest q
    | .fetch x p => fun q => if q = p ∧ x ∈ s.owners p then none else s.guest q
    | .leave x p => fun q => if q = p ∧ (s.guest p = some x ∨ s.owners p = [x]) then none else s.guest q
    | _ => s.guest
  turn := match e with
    | .answer x g p => match debtor s x g p with
      | some o => if s.due g o = 1 then fun q => if s.turn q = some g ∧ s.owners q = [o] then none else s.turn q
        else fun q => if q = p then some g else s.turn q
      | none => s.turn
    | .leave x p => fun q => if q = p ∧ (onAccount s x p = true ∨ x ∈ s.owners p) then none else s.turn q
    | _ => s.turn
  due g x := s.due g x + adds s e g x - pays s e g x
  leaves := match e with
    | .allow x z b => fun a c => if a = x ∧ c = z then b else s.leaves a c
    | _ => s.leaves
  bad z := if z = e.doer then (wrongs s e).isSome else match e with
    | .stop _ y _ => if z = y then false else s.bad z
    | _ => s.bad z

def start (common : P → Bool) : St R P := ⟨common, fun _ => [], fun _ => none, fun _ => none, fun _ _ => 0, fun _ _ => false, fun _ => false⟩

def st (common : P → Bool) : List (Ev R P) → St R P
  | [] => start common
  | e :: h => step (st common h) e

/-! ### Nothing old changes -/

def old : AE.Union.Ev R P → Ev R P
  | .use x p => .use x p
  | .meantime x p ok => .meantime x p ok
  | .answer x p => .answer x [x] p
  | .leave x p => .leave x p
  | .stop x y => .stop x y 0

/-- The two states say the same. -/
structure Same (u : AE.Union.St R P) (s : St R P) : Prop where
  c : ∀ p, s.common p = false
  o : ∀ p, s.owners p = (u.owner p).toList
  g : ∀ p, s.guest p = none
  t : ∀ p, s.turn p = (u.turn p).map fun z => [z]
  d : ∀ v x, s.due [v] x = u.due v x
  b : ∀ z, s.bad z = u.bad z

omit [DecidableEq P] in
theorem same_victim (u : AE.Union.St R P) (s : St R P) (k : Same u s) (x : R) (p : P) : victims s x p = (AE.Union.victim u x p).map fun z => [z] := by
  unfold victims AE.Union.victim base
  rw [k.c, k.t, k.o, k.g]
  cases u.turn p <;> cases u.owner p <;> simp <;> split <;> simp_all [eq_comm] <;> split <;> rfl

omit [DecidableEq P] in
theorem same_debtor (u : AE.Union.St R P) (s : St R P) (k : Same u s) (x : R) (p : P) : debtor s x [x] p = AE.Union.debtor u x p := by
  unfold debtor AE.Union.debtor
  rw [k.o]
  cases u.owner p with
  | none => rfl
  | some o =>
    simp only [Option.toList, k.c, k.g, k.t, k.d]
    cases u.turn p <;> simp

omit [DecidableEq P] in
theorem same_wrongs (u : AE.Union.St R P) (s : St R P) (k : Same u s) (e : AE.Union.Ev R P) : wrongs s (old e) = (AE.Union.wrongs u e).map fun z => [z] := by
  cases e with
  | use x p => exact same_victim u s k x p
  | meantime x p ok => cases ok <;> simp [old, wrongs, AE.Union.wrongs, same_victim u s k]
  | answer x p =>
    simp only [old, wrongs, AE.Union.wrongs, same_debtor u s k, same_victim u s k]
    split <;> rfl
  | leave x p => rfl
  | stop x y => simp only [old, wrongs, AE.Union.wrongs, k.b]; cases u.bad y <;> simp

omit [DecidableEq P] in
theorem same_account (u : AE.Union.St R P) (s : St R P) (k : Same u s) (x : R) (p : P) : onAccount s x p = decide (u.turn p = some x) := by
  unfold onAccount
  rw [k.t]
  cases u.turn p <;> simp [eq_comm]

omit [DecidableEq R] [DecidableEq P] in
theorem one_iff (o : Option R) (v : R) : (o.map fun z => [z]) = some [v] ↔ o = some v := by cases o <;> simp

omit [DecidableEq P] in
theorem same_adds (u : AE.Union.St R P) (s : St R P) (k : Same u s) (e : AE.Union.Ev R P) (v x : R) : adds s (old e) [v] x = AE.Union.adds u e v x := by
  have w := same_wrongs u s k e
  cases e with
  | stop y z =>
    unfold adds
    split <;> rfl
  | _ => simp only [adds, w, one_iff, AE.Union.adds]; simp [old, size, Ev.doer, AE.Union.Ev.doer]; congr

omit [DecidableEq P] in
theorem same_pays (u : AE.Union.St R P) (s : St R P) (k : Same u s) (e : AE.Union.Ev R P) (v x : R) : pays s (old e) [v] x = AE.Union.pays u e v x := by
  cases e with
  | answer y p => simp only [old, pays, AE.Union.pays, same_debtor u s k]; simp
  | _ => rfl

theorem same_takes (u : AE.Union.St R P) (s : St R P) (k : Same u s) (x : R) (p q : P) : takes s x p q = (AE.Union.takes u x p q).toList := by
  unfold takes AE.Union.takes
  rw [same_victim u s k, k.c, k.o, k.o]
  cases u.owner p <;> cases AE.Union.victim u x p <;> simp <;> split <;> simp_all

theorem same_step (u : AE.Union.St R P) (s : St R P) (k : Same u s) (e : AE.Union.Ev R P) : Same (AE.Union.step u e) (step s (old e)) where
  c := k.c
  o := by
    intro q
    cases e with
    | use x p => exact same_takes u s k x p q
    | meantime x p ok => exact k.o q
    | stop x y => exact k.o q
    | answer x p =>
      simp only [old, step, AE.Union.step, same_debtor u s k]
      split
      · exact k.o q
      · exact same_takes u s k x p q
    | leave x p =>
      simp only [old, step, AE.Union.step, same_account u s k, k.g, k.o]
      by_cases e : q = p
      · subst e
        cases u.owner q with
        | none => simp
        | some o => by_cases a : u.turn q = some x <;> by_cases b : o = x <;> simp [a, b]
      · simp [e]
  g := by
    intro q
    cases e <;> simp [old, step, k.g]
  t := by
    intro q
    cases e with
    | use x p => exact k.t q
    | meantime x p ok => exact k.t q
    | stop x y => exact k.t q
    | answer x p =>
      simp only [old, step, AE.Union.step, same_debtor u s k]
      cases AE.Union.debtor u x p with
      | none => exact k.t q
      | some o =>
        simp only [k.d]
        split
        · simp only [k.t, k.o]
          cases u.turn q <;> cases u.owner q <;> simp
          split <;> rfl
        · change (if q = p then some [x] else s.turn q) = Option.map (fun z => [z]) (if q = p then some x else u.turn q)
          split
          · rfl
          · exact k.t q
    | leave x p =>
      simp only [old, step, AE.Union.step, same_account u s k, k.o, k.t]
      by_cases e : q = p
      · subst e
        cases u.owner q <;> by_cases a : u.turn q = some x <;> simp [a, eq_comm] <;> split <;> rfl
      · simp [e]
  d := by
    intro v x
    change s.due [v] x + adds s (old e) [v] x - pays s (old e) [v] x = _
    rw [k.d, same_adds u s k, same_pays u s k]; rfl
  b := by
    intro z
    have w := same_wrongs u s k e
    cases e <;> simp [old, step, AE.Union.step, Ev.doer, AE.Union.Ev.doer, k.b] <;> simp only [old] at w <;> simp [w] <;> congr

theorem same_all (h : List (AE.Union.Ev R P)) : Same (AE.Union.st h) (st (fun _ => false) (h.map old)) := by
  induction h with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | cons e h ih => exact same_step _ _ ih e

/-- **On the old events the verdicts are the old ones**, after every history. -/
theorem old_verdicts (h : List (AE.Union.Ev R P)) (e : AE.Union.Ev R P) : wrongs (st (fun _ => false) (h.map old)) (old e) = (AE.Union.wrongs (AE.Union.st h) e).map fun z => [z] :=
  same_wrongs _ _ (same_all h) e

theorem old_books (h : List (AE.Union.Ev R P)) (v x : R) : (st (fun _ => false) (h.map old)).due [v] x = (AE.Union.st h).due v x := (same_all h).d v x

/-! ### After every history -/

theorem f_title_moves (s : St R P) (e : Ev R P) (q : P) (m : (step s e).owners q ≠ s.owners q) :
    (∃ x, e = .leave x q) ∨ (∃ x signed y, e = .admit x signed y q ∧ signedBy s signed y q) ∨
      (s.owners q = [] ∧ s.common q = false ∧ wrongs s e = none ∧ (step s e).owners q = [e.doer]) := by
  have tk : ∀ x p, takes s x p q ≠ s.owners q → s.owners q = [] ∧ s.common q = false ∧ victims s x p = none ∧ takes s x p q = [x] := by
    intro x p m
    unfold takes at m ⊢
    split at m
    · next c => obtain ⟨rfl, a, b, d⟩ := c; simp [a, b, d]
    · exact absurd rfl m
  cases e with
  | use x p => right; right; simpa [step, wrongs, Ev.doer] using tk x p m
  | answer x g p =>
    right; right
    simp only [step] at m ⊢
    split at m
    · exact absurd rfl m
    · next c => simpa [wrongs, Ev.doer, c] using tk x p m
  | leave x p =>
    left
    simp only [step] at m
    split at m
    · next c => exact ⟨x, by rw [c.1]⟩
    · exact absurd rfl m
  | admit x signed y p =>
    right; left
    simp only [step] at m
    split at m
    · next c => obtain ⟨rfl, c⟩ := c; exact ⟨x, signed, y, rfl, c⟩
    · exact absurd rfl m
  | meantime _ _ _ => exact absurd rfl m
  | lend _ _ _ => exact absurd rfl m
  | fetch _ _ => exact absurd rfl m
  | stop _ _ _ => exact absurd rfl m
  | allow _ _ _ => exact absurd rfl m

theorem common_stays (c : P → Bool) : ∀ h : List (Ev R P), (st c h).common = c
  | [] => rfl
  | _ :: h => common_stays c h

/-- **Nobody ever owns a common place, and using it wrongs nobody.** -/
theorem common_open (c : P → Bool) (p : P) (k : c p = true) (h : List (Ev R P)) : (st c h).owners p = [] ∧ ∀ x, wrongs (st c h) (.use x p) = none := by
  have o : ∀ h : List (Ev R P), (st c h).owners p = [] := by
    intro h
    induction h with
    | nil => rfl
    | cons e h ih =>
      by_cases m : (step (st c h) e).owners p = (st c h).owners p
      · exact m.trans ih
      · rcases f_title_moves _ e p m with ⟨x, rfl⟩ | ⟨x, l, y, _, s⟩ | ⟨_, n, _⟩
        · simp only [st, step, ih]; split <;> rfl
        · exact absurd ih s.1
        · rw [common_stays, k] at n; cases n
  exact ⟨o h, fun x => by simp [wrongs, victims, common_stays, k]⟩

def wronged (c : P → Bool) (g : List R) (x : R) : List (Ev R P) → Nat
  | [] => 0
  | e :: h => wronged c g x h + adds (st c h) e g x

def answered (c : P → Bool) (g : List R) (x : R) : List (Ev R P) → Nat
  | [] => 0
  | e :: h => answered c g x h + pays (st c h) e g x

omit [DecidableEq P] in
theorem f_pays_le (s : St R P) (e : Ev R P) (g : List R) (x : R) : pays s e g x ≤ s.due g x := by
  unfold pays
  cases e with
  | answer y k p =>
    simp only; split
    · next c =>
      obtain ⟨rfl, d⟩ := c
      unfold debtor at d
      split at d
      · split at d
        · next a => cases d; exact a.2.2.2.2.1
        · cases d
      · cases d
    · exact Nat.zero_le _
  | _ => exact Nat.zero_le _

/-- **The books balance**, groups, agents and excess force included. -/
theorem f_books (c : P → Bool) (g : List R) (x : R) : ∀ h : List (Ev R P), (st c h).due g x + answered c g x h = wronged c g x h := by
  intro h
  induction h with
  | nil => rfl
  | cons e h ih =>
    have := f_pays_le (st c h) e g x
    simp only [st, step, answered, wronged]
    omega

/-! ### Force -/

theorem f_enforce (s : St R P) (e : Ev R P) (w : (wrongs s e).isSome = true) (z : R) : wrongs (step s e) (.stop z e.doer 0) = none := by
  have b : (step s e).bad e.doer = true := by simp only [step, ite_true]; exact w
  simp [wrongs, b]

theorem f_right_safe (s : St R P) (e : Ev R P) (w : wrongs s e = none) (z : R) (over : Nat) : wrongs (step s e) (.stop z e.doer over) = some [e.doer] := by
  have b : (step s e).bad e.doer = false := by simp only [step, ite_true, w]; rfl
  simp [wrongs, b]

/-- **Excess is a wrong to the one it hits, a wrongdoer or not, and owed for by its size**; what that one owes others stands. -/
theorem f_excess (s : St R P) (z y : R) (over : Nat) (pos : 0 < over) :
    wrongs s (.stop z y over) = some [y] ∧ (step s (.stop z y over)).due [y] z = s.due [y] z + over ∧ ∀ g, y ≠ z → (step s (.stop z y over)).due g y = s.due g y := by
  have w : wrongs s (.stop z y over) = some [y] := by simp [wrongs, Nat.pos_iff_ne_zero.1 pos]
  refine ⟨w, by simp [step, adds, pays, w, Ev.doer, size], fun g ne => ?_⟩
  simp [step, adds, pays, Ev.doer, Ne.symm ne]

/-! ### Acting for another, and lending -/

omit [DecidableEq P] in
/-- **Collecting for another without its leave is a wrong**, as any use of that place would be. -/
theorem no_leave_wrong (s : St R P) (x v o : R) (p : P) (ne : v ≠ x) (n : s.leaves v x = false) (ow : s.owners p = [o]) (xo : x ≠ o) (c : s.common p = false) (g : s.guest p = none)
    (t : s.turn p = none) : wrongs s (.answer x [v] p) = some [o] := by
  have d : debtor s x [v] p = none := by simp [debtor, ow, ne, n]
  simp [wrongs, d, victims, c, t, base, g, ow, xo]

omit [DecidableEq P] in
theorem f_no_debtor (s : St R P) (x : R) (g : List R) (p : P) (b : s.guest p ≠ none ∨ 1 < (s.owners p).length) : debtor s x g p = none := by
  unfold debtor
  split
  · next o e =>
    rcases b with b | b
    · simp [b]
    · rw [e] at b; exact absurd b (by simp)
  · rfl

/-- **A debtor can shut its creditor out by lending the place.** -/
theorem lend_evades (s : St R P) (o y : R) (p : P) (ow : s.owners p = [o]) (ne : y ≠ o) (t : s.turn p = none) (g : s.guest p = none) (x : R) (k : List R) :
    wrongs s (.lend o y p) = none ∧ debtor (step s (.lend o y p)) x k p = none :=
  ⟨rfl, f_no_debtor _ x k p (Or.inl (by simp [step, ow, ne, t, g]))⟩

/-- **Or by taking in a partner.** -/
theorem admit_evades (s : St R P) (o y : R) (p : P) (ow : s.owners p = [o]) (ne : y ≠ o) (t : s.turn p = none) (g : s.guest p = none) (x : R) (k : List R) :
    wrongs s (.admit o [o] y p) = none ∧ debtor (step s (.admit o [o] y p)) x k p = none := by
  refine ⟨rfl, f_no_debtor _ x k p (Or.inr ?_)⟩
  have b : signedBy s [o] y p := ⟨by simp [ow], by simp [ow], by simp [ow, ne], g, t⟩
  simp [step, b, ow]

/-- `1` takes place 10 and takes in `2`; `3` takes 20 and then uses 10; `1` collects with `2`'s leave in 20, then `3` has it back and lends it to `4`. Oldest first. -/
def tale : List (Ev Nat Nat) := [.use 1 10, .admit 1 [1] 2 10, .use 3 20, .use 3 10, .answer 1 [2, 1] 20, .allow 2 1 true, .answer 1 [2, 1] 20, .use 3 20, .lend 3 4 20, .use 4 20, .use 3 20]

def told (s : St Nat Nat) : List (Ev Nat Nat) → List (Option (List Nat))
  | [] => []
  | e :: l => wrongs s e :: told (step s e) l

/-- The co-owners are wronged together; collecting before the other's leave is a wrong, after it not; the lender that uses the place without calling it back wrongs the borrower. -/
theorem tale_told : told (start fun _ => false) tale = [none, none, none, some [2, 1], some [3], none, none, none, none, none, some [4]] := by decide

end AE.Full

/-! ## Several wrongs, and losses that could have been averted (#123)

#115 finds a loss by leaving one taking out of the record. With several wrongs that goes astray.
* *Leaving out.* Where a loss took both of two wrongs (one breaks the door, another steals), leaving out either removes it, so each would owe the whole and the victim have it twice (`both_needed`); where either would have done, neither owes anything (`either_enough`). The two shares come to the loss exactly
  when the wrongs' separate losses do (`shares_exact`).
* *In turn.* Let each act answer for what it added to the loss when it was done. The shares then always come to the loss (`turns_total`), and this is the only division that does so after every act and that no later act changes (`turns_unique`). So a wrongdoer doesn't answer for what others wrongly do later: they do.
* *Averting.* A loss `l` its victim could have averted at a cost `c`. If letting it grow counts as the victim's own act (the reading of C12 on which a hazard spreads by its holder's act), the wrongdoer owes the lesser of the two; if as nobody's, the whole. On the first a victim that doesn't avert, though it was
  cheaper, bears the difference, so it has a reason to (`averts_iff`); on the second it has none (`no_reason`). -/

namespace AE.Causes

/-- The loss leaving out the first wrong removes, and the second. `loss a b`: what is lost if the first is done (`a`) and the second (`b`). -/
def without1 (loss : Bool → Bool → Nat) : Nat := loss true true - loss false true
def without2 (loss : Bool → Bool → Nat) : Nat := loss true true - loss true false

/-- **Where both were needed, leaving out charges the loss twice.** -/
theorem both_needed (l : Nat) : without1 (fun a b => if a && b then l else 0) + without2 (fun a b => if a && b then l else 0) = 2 * l := by
  simp [without1, without2]; omega

/-- **Where either was enough, it charges nobody.** -/
theorem either_enough (l : Nat) : without1 (fun a b => if a || b then l else 0) = 0 ∧ without2 (fun a b => if a || b then l else 0) = 0 := by
  simp [without1, without2]

theorem shares_exact (loss : Bool → Bool → Nat) (a : loss false true ≤ loss true true) (b : loss true false ≤ loss true true) :
    without1 loss + without2 loss = loss true true ↔ loss true true = loss true false + loss false true := by
  unfold without1 without2; omega

/-- What the first `n` acts owe together, act `i` owing `owe i`. -/
def sum (owe : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sum owe n + owe n

/-- **What each act added comes to the whole loss**, whatever the acts. `f n`: the loss after `n` acts. -/
theorem turns_total (f : Nat → Nat) (z : f 0 = 0) (grows : ∀ n, f n ≤ f (n + 1)) : ∀ n, sum (fun i => f (i + 1) - f i) n = f n := by
  intro n
  induction n with
  | zero => exact z.symm
  | succ n ih => have := grows n; simp only [sum]; omega

/-- **And no other division does**, if it is to come to the loss after every act and no later act may change a share. -/
theorem turns_unique (f : Nat → Nat) (owe : Nat → Nat) (total : ∀ n, sum owe n = f n) (i : Nat) : owe i = f (i + 1) - f i := by
  have a := total (i + 1); have b := total i
  simp only [sum] at a; omega

/-! ### Averting -/

/-- What the wrongdoer owes for a loss `l` that could have been averted for `c`, if letting it grow is the victim's own act (`own`) or nobody's. -/
def owes (own : Bool) (l c : Nat) : Nat := if own then min l c else l

/-- What the victim is left bearing. If it averts, it is owed what averting cost. -/
def bears (own averts : Bool) (l c : Nat) : Nat := if averts then c - c else l - owes own l c

/-- **If letting it grow is its own act, a victim does better by averting exactly when that costs less.** -/
theorem averts_iff (l c : Nat) : bears true true l c < bears true false l c ↔ c < l := by simp [bears, owes]; omega

/-- **If it is nobody's, it has no reason to.** -/
theorem no_reason (l c : Nat) : bears false false l c = bears false true l c := by simp [bears, owes]

end AE.Causes

/-! ## Who bears a loss (#124)

Compensation rests on liability (R7″), a reading. Here it is set against its rivals by asking who is left with less. Count what each robot is entitled to in rounds of use, before a wrong (`f`) and after it is answered (`g`). A good destroyed is gone, so the total falls by `n`, and somebody bears it.
* If nobody but the wrongdoer ends with more or less, the wrongdoer bears exactly the loss: liability (`falls_on_doer`).
* If the wrongdoer bears less, someone who did no wrong is left with less: the victim, if nothing is owed (R7), or everyone, if all contribute (`else_innocent`). If it bears more, someone gains by the wrong (`else_gain`), as a surcharge under R7′ would have it.
* A wrongdoer that has less than it destroyed can't bear it all, and someone else must (`short`).
So liability is the one rule on which a wrong changes nobody's entitlement but its doer's. That is R5 (what is one's own is let go only by one's own act) and R21 (a forbidden use changes nothing), read of what a robot is entitled to and not only of the thing. The step from thing to entitlement is what the rival R7 denies: the thing is gone, and nobody owns its worth. -/

namespace AE.Bear

variable {R : Type}

def total (l : List R) (f : R → Nat) : Nat := (l.map f).sum

theorem total_same (l : List R) (f g : R → Nat) (s : ∀ y ∈ l, g y = f y) : total l g = total l f := by
  unfold total; rw [List.map_congr_left s]

theorem total_le (l : List R) (f g : R → Nat) (s : ∀ y ∈ l, f y ≤ g y) : total l f ≤ total l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have := ih fun y m => s y (List.mem_cons_of_mem _ m)
    have := s a (List.mem_cons_self ..)
    simp only [total, List.map_cons, List.sum_cons] at *; omega

/-- The wrongdoer `x` and the others. -/
theorem total_doer (x : R) (l : List R) (f : R → Nat) : total (x :: l) f = f x + total l f := by simp [total]

/-- **If nobody else ends with more or less, the loss falls on whoever did the wrong**, all of it and no more. -/
theorem falls_on_doer (x : R) (l : List R) (f g : R → Nat) (n : Nat) (gone : total (x :: l) g + n = total (x :: l) f) (others : ∀ y ∈ l, g y = f y) : g x + n = f x := by
  have := total_same l f g others
  rw [total_doer, total_doer] at gone; omega

/-- **If it bears less, someone who did no wrong is left with less.** -/
theorem else_innocent (x : R) (l : List R) (f g : R → Nat) (n : Nat) (gone : total (x :: l) g + n = total (x :: l) f) (less : f x < g x + n) : ∃ y ∈ l, g y < f y := by
  refine Classical.byContradiction fun no => ?_
  have := total_le l f g fun y m => Nat.le_of_not_lt fun k => no ⟨y, m, k⟩
  rw [total_doer, total_doer] at gone; omega

/-- **If it bears more, someone gains by the wrong.** -/
theorem else_gain (x : R) (l : List R) (f g : R → Nat) (n : Nat) (gone : total (x :: l) g + n = total (x :: l) f) (more : g x + n < f x) : ∃ y ∈ l, f y < g y := by
  refine Classical.byContradiction fun no => ?_
  have := total_le l g f fun y m => Nat.le_of_not_lt fun k => no ⟨y, m, k⟩
  rw [total_doer, total_doer] at gone; omega

/-- **A wrongdoer with less than it destroyed can't bear it all.** -/
theorem short (x : R) (l : List R) (f g : R → Nat) (n : Nat) (gone : total (x :: l) g + n = total (x :: l) f) (poor : f x < n) : ∃ y ∈ l, g y < f y :=
  else_innocent x l f g n gone (by omega)

end AE.Bear

/-! ## A pause or an end (#125)

The rival to lasting title opens a thing once its user's act is plainly over (#84, #85). When is that? A use may have pauses: sowing and harvest, a long thought. Let a use be the rounds in which it goes on, and let a rule say when the thing is open to others, from what could be seen so far (R25), never while the use has rounds to come
(R17: an act once begun may be finished). `possible` holds the uses a robot might be about.
* The most open rule that does both opens the thing exactly when no possible use that fits what was seen has rounds to come (`pause_fixed`).
* If any use might be only paused, the thing is never open, however long nothing is done: title lasts until it is let go (`lasts`).
* A set time after which a use counts as over breaks any use with a longer pause (`limit_breaks`), and stands only if everyone knows no use pauses longer (`limit_stands`).
So the rival needs an end others can tell from a pause, and with a robot free to go on only letting go shows that. This uses neither openness (R13) nor R23. -/

namespace AE.Pause

/-- The rounds in which a use goes on. -/
abbrev Use := Nat → Prop

def Agree (u v : Use) (t : Nat) : Prop := ∀ s, s < t → (u s ↔ v s)

def ToCome (u : Use) (t : Nat) : Prop := ∃ s, t ≤ s ∧ u s

/-- Whether the thing is open to others at `t`, its user having used it as `u` says. -/
abbrev Rule := Use → Nat → Prop

/-- R25: it turns only on what was seen before `t`. -/
def Seen (O : Rule) : Prop := ∀ u v t, Agree u v t → (O u t ↔ O v t)

/-- R17: no possible use is cut off with rounds to come. -/
def Finishes (possible : Use → Prop) (O : Rule) : Prop := ∀ u t, possible u → ToCome u t → ¬ O u t

/-- No possible use that fits what was seen has rounds to come. -/
def over (possible : Use → Prop) : Rule := fun u t => ∀ v, possible v → Agree u v t → ¬ ToCome v t

/-- **The most open rule there is.** -/
theorem pause_fixed (possible : Use → Prop) : Seen (over possible) ∧ Finishes possible (over possible) ∧ ∀ O, Seen O → Finishes possible O → ∀ u t, O u t → over possible u t := by
  refine ⟨fun u v t a => ⟨fun o w p b => o w p fun s l => (a s l).trans (b s l), fun o w p b => o w p fun s l => (a s l).symm.trans (b s l)⟩, fun u t p c o => o u p (fun _ _ => Iff.rfl) c, ?_⟩
  intro O s f u t o v p a c
  exact f v t p c ((s u v t a).1 o)

/-- **If any use might be only paused, title lasts**: nothing done, for however long, opens the thing. -/
theorem lasts (O : Rule) (s : Seen O) (f : Finishes (fun _ => True) O) (u : Use) (t : Nat) : ¬ O u t := fun o =>
  (pause_fixed _).2.2 O s f u t o (fun r => (r < t ∧ u r) ∨ r = t) trivial
    (fun _ l => ⟨fun h => Or.inl ⟨l, h⟩, fun h => h.elim (·.2) fun e => absurd e (Nat.ne_of_lt l)⟩) ⟨t, Nat.le_refl _, Or.inr rfl⟩

/-- Open once nothing was done for `k` rounds. -/
def limit (k : Nat) : Rule := fun u t => k ≤ t ∧ ∀ s, t ≤ s + k → s < t → ¬ u s

/-- **A set time breaks any use with a longer pause.** -/
theorem limit_breaks (k : Nat) (possible : Use → Prop) (u : Use) (p : possible u) (a : Nat) (pause : ∀ s, a < s → s ≤ a + k → ¬ u s) (c : ToCome u (a + k + 1)) :
    ¬ Finishes possible (limit k) := fun f =>
  f u (a + k + 1) p c ⟨by omega, fun s l m => pause s (by omega) (by omega)⟩

/-- **It stands where no use pauses that long.** -/
theorem limit_stands (k : Nat) (possible : Use → Prop) (short : ∀ u, possible u → ∀ t, ToCome u t → k ≤ t → ∃ s, t ≤ s + k ∧ s < t ∧ u s) : Finishes possible (limit k) := by
  intro u t p c o
  obtain ⟨s, l, m, h⟩ := short u p t c o.1
  exact o.2 s l m h

end AE.Pause

/-! ## The world in common, and visible need (#126)

R30 and R31 are the premises that tell against common ownership and against the needy first (#109, #110).
* *In common.* "Nothing may be used until everyone has agreed." Agreeing is an act too, and it is done from somewhere. If that needs everyone's agreement as well, nobody may ever do anything, agree included (`strict_silent`), so the rule can't be proposed or accepted under itself. That needs no R30. The rival must leave free the places people
  agree from (`exempt_speaks`), and then it stands against R30 only; but while anyone never agrees, being absent or unborn, nothing outside those places is ever open (`one_missing`).
* *Need.* "The needy first, for a thing nobody uses." It refuses a use that would stop nobody's, so whoever holds R27 or R26 has excluded it already, and R31 is needed only on the way through R30 (`need_refuses`). And a robot it refuses can come to be permitted by wasting what it has (`waste_pays`); a rule that asks how the need arose looks at acts, as R31 says. -/

namespace AE.Commons

variable {R T : Type}

/-- `x` uses `t`; or `y`, standing on `s`, agrees to `x`'s using `t`. -/
inductive Ev (R T : Type) where
  | use (x : R) (t : T)
  | agree (y : R) (s : T) (x : R) (t : T)

/-- Who uses what in this act. -/
def Ev.takes : Ev R T → R × T
  | .use x t => (x, t)
  | .agree y s _ _ => (y, s)

/-- Free without anyone's agreement, or agreed to by all. -/
def May (free : R → T → Prop) (h : List (Ev R T)) (x : R) (t : T) : Prop := free x t ∨ ∀ y, ∃ s, Ev.agree y s x t ∈ h

def Lawful (free : R → T → Prop) : List (Ev R T) → Prop
  | [] => True
  | e :: h => May free h e.takes.1 e.takes.2 ∧ Lawful free h

/-- **If nothing is free, nobody may ever do anything**, agreeing included. -/
theorem strict_silent (r : R) : ∀ h : List (Ev R T), Lawful (fun _ _ => False) h → h = [] := by
  intro h
  induction h with
  | nil => intro _; rfl
  | cons e h ih =>
    intro l
    have z := ih l.2
    subst z
    rcases l.1 with f | f
    · exact f.elim
    · obtain ⟨_, m⟩ := f r; cases m

/-- With a place of one's own to agree from, everyone may agree, and what all agreed to is open. -/
theorem exempt_speaks (free : R → T → Prop) (own : R → T) (o : ∀ y, free y (own y)) (l : List R) (x : R) (t : T) :
    Lawful free (l.map fun y => .agree y (own y) x t) ∧ ((∀ y, y ∈ l) → May free (l.map fun y => .agree y (own y) x t) x t) := by
  refine ⟨?_, fun all => Or.inr fun y => ⟨own y, List.mem_map.2 ⟨y, all y, rfl⟩⟩⟩
  induction l with
  | nil => trivial
  | cons y l ih => exact ⟨Or.inl (o y), ih⟩

/-- **While anyone never agrees, nothing else is ever open.** -/
theorem one_missing (free : R → T → Prop) (y : R) (h : List (Ev R T)) (absent : ∀ s x t, Ev.agree y s x t ∉ h) (x : R) (t : T) (n : ¬ free x t) : ¬ May free h x t := by
  rintro (f | f)
  · exact n f
  · obtain ⟨s, m⟩ := f y; exact absent s x t m

/-! ### Need -/

/-- Who may take up a thing nobody uses, if the needy come first: `have' y` is what `y` has. -/
def needyFirst (have' : R → Nat) (y : R) : Prop := have' y = 0 ∨ ∀ z, have' z ≠ 0

/-- A start that would stop nobody's use is permitted (R26). -/
def Liberty (users : List R) (start : R → Prop) : Prop := users = [] → ∀ y, start y

/-- **It refuses what stops nobody**, as soon as one is needy and another isn't. -/
theorem need_refuses (have' : R → Nat) (y z : R) (a : have' y ≠ 0) (b : have' z = 0) : ¬ Liberty [] (needyFirst have') := fun l =>
  (l rfl y).elim a fun n => n z b

/-- **Wasting what one has pays.** -/
theorem waste_pays [DecidableEq R] (have' : R → Nat) (y z : R) (a : have' y ≠ 0) (b : have' z = 0) :
    ¬ needyFirst have' y ∧ needyFirst (fun w => if w = y then 0 else have' w) y :=
  ⟨fun p => p.elim a fun n => n z b, Or.inl (by simp)⟩

end AE.Commons

/-! ## What spoils a use (#127)

#113 permits another's use of an owner's thing between acts if it leaves the thing fit, and took what is fit as given. Who is to say? If the owner's word settled it, a wish would bar anything (#112). Take only what others can tell (R25): the states in which the use has been seen to go on (`seen`). What the use needs is some condition true of them all, and others
can't rule out any such condition.
* Then the thing is sure to be fit exactly if it is left in a state in which the use has gone on (`fit_iff`): as it was found, or as it has been before.
* If everyone can tell that some differences don't matter to it, it is enough to leave it in a state no different in what might (`fit_upto`), and an owner that says less is needed permits more (`says_less`); one that claims more than was seen bars nothing by it, since what was seen serves whatever it needs (`claims_more`).
* Uses that each leave it so leave it so together, however many (`visits`). Wear is no exception: the crossing that first leaves the path worse than it has ever been used is the one that spoils it (`wear_first`).
So spoiling isn't an input any more, only the record is, and which differences everyone can tell are idle. -/

namespace AE.Spoil

variable {S : Type}

/-- What the use might need: any condition that held whenever it was seen to go on. -/
def Need (seen : S → Prop) (N : S → Prop) : Prop := ∀ s, seen s → N s

/-- Fit whatever it needs. -/
def Fit (seen : S → Prop) (s : S) : Prop := ∀ N, Need seen N → N s

/-- **Fit is as the use has gone on before.** -/
theorem fit_iff (seen : S → Prop) (s : S) : Fit seen s ↔ seen s := ⟨fun f => f seen fun _ h => h, fun h _ n => n s h⟩

/-- **Up to differences everyone can tell are idle**, `same s t`. -/
theorem fit_upto (seen : S → Prop) (same : S → S → Prop) (refl : ∀ s, same s s) (trans : ∀ a b c, same a b → same b c → same a c) (s : S) :
    (∀ N, Need seen N → (∀ a b, same a b → N a → N b) → N s) ↔ ∃ t, seen t ∧ same t s := by
  constructor
  · intro f
    exact f (fun s => ∃ t, seen t ∧ same t s) (fun t h => ⟨t, h, refl t⟩) fun a b k ⟨t, h, q⟩ => ⟨t, h, trans t a b q k⟩
  · rintro ⟨t, h, q⟩ N n c
    exact c t s q (n t h)

/-- An owner that says a condition is enough permits whatever meets it. -/
theorem says_less (seen enough : S → Prop) (s : S) (h : seen s ∨ enough s) : ∀ N, Need seen N → (∀ t, enough t → N t) → N s := fun _ n e => h.elim (n s) (e s)

/-- **Claiming to need more bars nothing** that was seen to serve. -/
theorem claims_more (seen claimed : S → Prop) (s : S) (h : seen s) : Need seen claimed → claimed s := fun n => n s h

/-- **Any number of uses that each leave it fit leave it fit.** -/
theorem visits (seen : S → Prop) (s : S) (h : seen s) : ∀ l : List (S → S), (∀ v ∈ l, ∀ t, Fit seen t → Fit seen (v t)) → Fit seen (l.foldr (fun v t => v t) s) := by
  intro l
  induction l with
  | nil => intro _; exact (fit_iff seen s).2 h
  | cons v l ih => intro a; exact a v (List.mem_cons_self ..) _ (ih fun w m => a w (List.mem_cons_of_mem _ m))

/-- **Wear**: if the use has gone on at every wear up to `k`, the crossing from `k` to `k + 1` spoils it, and none before does. -/
theorem wear_first (k n : Nat) : Fit (fun w => w ≤ k) (n + 1) ↔ n < k := by rw [fit_iff]; exact Iff.rfl

end AE.Spoil

/-! ## Holding a killer (#128)

The author decided that the kernel holds a killer until its victim's heir pardons it, and adopted restraint until settlement (R7‴) for that case. Read an attack as #125 reads a use: rounds in which it goes on, with pauses. Whether it is over turns on what was seen, and who bears the doubt decides.
* If nobody may be let go whose attack might have rounds to come, and any attack might be only paused, a killer is never let go for lack of further attacks (`doubt_holds`): that is R7‴, with the doubt on the aggressor (R15).
* If it may be held only when what was seen shows that the attack goes on, it is never held (`proof_frees`), since any attack might also be over. That is R7.
* The first holds some whose attack is in fact over (`holds_harmless`). That is its price, and only a settlement or a pardon, which others can see, ends it. -/

namespace AE.Pause

/-- `O u t`: an attacker whose attack was `u` is let go at `t`. -/
theorem doubt_holds (O : Rule) (seen : Seen O) (safe : Finishes (fun _ => True) O) (u : Use) (t : Nat) : ¬ O u t := lasts O seen safe u t

/-- What was seen shows that it goes on. -/
def Shown (u : Use) (t : Nat) : Prop := ∀ v, Agree u v t → ToCome v t

/-- **With the burden on the others, nobody is ever held.** -/
theorem proof_frees (u : Use) (t : Nat) : ¬ Shown u t := fun s => by
  obtain ⟨r, l, h⟩ := s (fun r => r < t ∧ u r) fun _ l => ⟨fun h => ⟨l, h⟩, fun h => h.2⟩
  exact absurd h.1 (Nat.not_lt.2 l)

/-- **With it on the attacker, one whose attack is over is held as well.** -/
theorem holds_harmless : ∃ (u : Use) (t : Nat), ¬ ToCome u t ∧ ∀ O, Seen O → Finishes (fun _ => True) O → ¬ O u t :=
  ⟨fun s => s = 0, 1, fun ⟨s, l, e⟩ => by omega, fun O a b => lasts O a b _ _⟩

end AE.Pause

/-! ## Goods out of a creditor's reach (#129)

A creditor may use its debtor's goods up to the damage (R7″). May the debtor pass them on (question 022)? Count in rounds of use: `a y` is what `y` has, `b y` how much of it answers for a wrong done to one creditor. A deal moves `n` from `y` to `z`, net of what `z` gave for it, so a fair exchange moves nothing.
* `passes`: of the claim, as much goes along as what `y` keeps doesn't cover. It is the least that leaves the creditor what it could reach (`passes_least`), and after any run of deals it can reach as much as before (`never_lost`).
* The receiver never ends with less of its own than it had (`receiver_keeps`): the claim is never more than what it got for nothing. What passes free is what was the giver's own (`gives_own`).
* The rivals: if nothing goes along, a gift leaves the creditor with nothing (`free_loses`). If a debtor may not deal at all, that forbids deals that cost the creditor nothing (`ban_idle`).
* A claim nobody else could tell of doesn't go along (`untold`), and then the creditor bears it. -/

namespace AE.Follow

variable {R : Type} [DecidableEq R]

/-- What a creditor can reach of `a`, where `b` is claimed. -/
def reach (b a : Nat) : Nat := min b a

/-- How much of the claim goes along with `n`. -/
def passes (b a n : Nat) : Nat := reach b a - (a - n)

/-- **The least that leaves the creditor what it had**, however much of the claim the giver still bears. -/
theorem passes_least (b a n : Nat) (h : n ≤ a) :
    reach b a ≤ reach (b - passes b a n) (a - n) + passes b a n ∧ ∀ b' p, reach b a ≤ reach b' (a - n) + p → passes b a n ≤ p := by
  unfold passes reach; constructor
  · omega
  · intro b' p; omega

/-- **What passes free was the giver's own.** -/
theorem gives_own (b a n : Nat) (h : n ≤ a) : n - passes b a n ≤ a - b := by unfold passes reach; omega

/-- **The receiver keeps all it had**, whatever claims it answers for already. -/
theorem receiver_keeps (b a n b' a' : Nat) (h : n ≤ a) : a' - b' ≤ (a' + n) - (b' + passes b a n) := by unfold passes reach; omega

/-- A debtor that keeps enough passes the rest on free. -/
theorem covered_free (b a n : Nat) (h : b ≤ a - n) : passes b a n = 0 := by unfold passes reach; omega

/-! ### Any run of deals -/

structure St (R : Type) where
  has : R → Nat
  claim : R → Nat

structure Deal (R : Type) where
  giver : R
  taker : R
  net : Nat

def deal (s : St R) (d : Deal R) : St R :=
  if d.giver = d.taker ∨ s.has d.giver < d.net then s else
    let p := passes (s.claim d.giver) (s.has d.giver) d.net
    ⟨fun y => if y = d.giver then s.has y - d.net else if y = d.taker then s.has y + d.net else s.has y,
     fun y => if y = d.giver then s.claim y - p else if y = d.taker then s.claim y + p else s.claim y⟩

def deals (s : St R) (l : List (Deal R)) : St R := l.foldl deal s

/-- What the creditor can reach, over the robots in `l`. -/
def all (l : List R) (s : St R) : Nat := (l.map fun y => reach (s.claim y) (s.has y)).sum

theorem sum_two (f g : R → Nat) (x z : R) (ne : x ≠ z) (o : ∀ y, y ≠ x → y ≠ z → g y = f y) :
    ∀ l : List R, l.Nodup → (l.map g).sum + (if x ∈ l then f x else 0) + (if z ∈ l then f z else 0) = (l.map f).sum + (if x ∈ l then g x else 0) + (if z ∈ l then g z else 0) := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro nd
    have i := ih (List.nodup_cons.1 nd).2
    have na := (List.nodup_cons.1 nd).1
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    by_cases e : x = a
    · subst e
      have : z ≠ x := fun h => ne h.symm
      simp [na, this] at i ⊢; omega
    · by_cases e' : z = a
      · subst e'
        simp [na, ne] at i ⊢; omega
      · have := o a (Ne.symm e) (Ne.symm e')
        simp [e, e'] at i ⊢; omega

theorem deal_keeps (l : List R) (nd : l.Nodup) (m : ∀ y, y ∈ l) (s : St R) (d : Deal R) : all l s ≤ all l (deal s d) := by
  unfold deal
  split
  · exact Nat.le_refl _
  · next c =>
    have ne : d.giver ≠ d.taker := fun h => c (Or.inl h)
    have en : d.net ≤ s.has d.giver := Nat.le_of_not_lt fun h => c (Or.inr h)
    have t := sum_two (fun y => reach (s.claim y) (s.has y)) (fun y => reach ((if y = d.giver then s.claim y - passes (s.claim d.giver) (s.has d.giver) d.net else if y = d.taker then s.claim y + passes (s.claim d.giver) (s.has d.giver) d.net else s.claim y)) (if y = d.giver then s.has y - d.net else if y = d.taker then s.has y + d.net else s.has y)) d.giver d.taker ne (fun y a b => by simp [a, b]) l nd
    simp only [m, ite_true, Ne.symm ne, ite_false] at t
    unfold all
    simp only [passes, reach] at t ⊢
    omega

/-- **No run of deals puts anything out of the creditor's reach.** -/
theorem never_lost (l : List R) (nd : l.Nodup) (m : ∀ y, y ∈ l) (ds : List (Deal R)) : ∀ s : St R, all l s ≤ all l (deals s ds) := by
  induction ds with
  | nil => exact fun s => Nat.le_refl _
  | cons d ds ih => exact fun s => Nat.le_trans (deal_keeps l nd m s d) (ih (deal s d))

/-- **No deal between others costs anyone what is its own.** -/
theorem others_keep (s : St R) (d : Deal R) (y : R) (h : y ≠ d.giver) : s.has y - s.claim y ≤ (deal s d).has y - (deal s d).claim y := by
  unfold deal
  split
  · exact Nat.le_refl _
  · next c =>
    have en : d.net ≤ s.has d.giver := Nat.le_of_not_lt fun h => c (Or.inr h)
    simp only [h, ite_false]
    split
    · exact receiver_keeps _ _ _ _ _ en
    · exact Nat.le_refl _

/-! ### The rivals -/

/-- **If nothing goes along, giving all away leaves the creditor nothing.** -/
theorem free_loses (b a : Nat) (h : 0 < reach b a) : reach b (a - a) = 0 ∧ 0 < reach b a := ⟨by unfold reach; omega, h⟩

/-- **To forbid a debtor every deal is idle**: with one round owed and two in hand, one may go and the creditor loses nothing. -/
theorem ban_idle : ∃ b a n, 0 < b ∧ 0 < n ∧ n ≤ a ∧ reach b (a - n) = reach b a := ⟨1, 2, 1, by decide⟩

/-- **What nobody could tell of doesn't go along**; `b` of it could be told, and the creditor is short of the rest. -/
theorem untold (b a : Nat) : passes 0 a a = 0 ∧ reach b a - (reach 0 a + reach b (a - a)) = reach b a := by unfold passes reach; omega

end AE.Follow

/-! ## Why only killers? (#130)

#128 holds a killer until a pardon and nobody else. Three grounds were given or suggest themselves, and each is tested by asking what else it reaches.
* *The attack might be only paused.* That is so of every attack, whatever was seen (`always_doubt`), so a ground that looks at nothing else holds every aggressor or none (`all_or_none`), those who have paid included.
* *The wrong is unsettled.* That holds an aggressor that can't pay as well; it draws the line at killers only if everyone else pays (`unsettled_line`). But holding a debtor doesn't settle anything: let go, one that earns settles in the end, held it never does (`free_settles`, `held_never`). So for a debt that can be paid, holding defeats what it waits for.
* *What is at stake can't be made good.* If the attack goes on, someone dies. That spares debtors, but it reaches whoever attacks a life, whether or not anyone has died yet (`stakes_line`), and says nothing of who may lift it.
So no one of these grounds gives the line the author drew; the third comes nearest. -/

namespace AE.Limit

/-- **Every attack might be only paused.** -/
theorem always_doubt (u : AE.Pause.Use) (t : Nat) : ∃ v, AE.Pause.Agree u v t ∧ AE.Pause.ToCome v t :=
  ⟨fun r => u r ∨ r = t, fun _ l => ⟨Or.inl, fun h => h.elim id fun e => absurd e (Nat.ne_of_lt l)⟩, t, Nat.le_refl _, Or.inr rfl⟩

/-- **A ground that looks only at that doubt holds all or none.** -/
theorem all_or_none (H : AE.Pause.Use → Nat → Prop)
    (g : ∀ u t u' t', ((∃ v, AE.Pause.Agree u v t ∧ AE.Pause.ToCome v t) ↔ ∃ v, AE.Pause.Agree u' v t' ∧ AE.Pause.ToCome v t') → (H u t ↔ H u' t')) :
    (∀ u t, H u t) ∨ ∀ u t, ¬ H u t :=
  (Classical.em (H (fun _ => False) 0)).imp (fun h _ _ => (g _ _ _ _ ⟨fun _ => always_doubt _ _, fun _ => always_doubt _ _⟩).1 h)
    fun h _ _ k => h ((g _ _ _ _ ⟨fun _ => always_doubt _ _, fun _ => always_doubt _ _⟩).1 k)

/-- An aggressor whose attack is no longer seen to go on: whether someone died of it, whether someone would if it went on, what it still owes in goods and what it has, and whether it was pardoned. -/
structure Case where
  killed : Bool
  lethal : Bool
  owes : Nat
  has : Nat
  pardoned : Bool

/-- #128. -/
def killers (c : Case) : Prop := c.killed = true ∧ c.pardoned = false

/-- R7‴ as it stands: a death or a debt it can't pay. -/
def unsettled (c : Case) : Prop := (c.killed = true ∨ c.has < c.owes) ∧ c.pardoned = false

/-- Held while a life is at stake. -/
def stakes (c : Case) : Prop := c.lethal = true ∧ c.pardoned = false

/-- **"Until it settles" draws the line at killers only where everyone else can pay.** -/
theorem unsettled_line (among : Case → Prop) :
    (∀ c, among c → (unsettled c ↔ killers c)) ↔ ∀ c, among c → c.killed = false → c.pardoned = false → c.owes ≤ c.has := by
  constructor
  · intro h c a k p
    refine Nat.le_of_not_lt fun l => ?_
    have := ((h c a).1 ⟨Or.inr l, p⟩).1
    rw [k] at this; cases this
  · intro h c a
    refine ⟨fun ⟨u, p⟩ => ⟨?_, p⟩, fun ⟨k, p⟩ => ⟨Or.inl k, p⟩⟩
    cases k : c.killed with
    | true => rfl
    | false => exact u.elim (fun e => by rw [k] at e; exact e) fun l => absurd (h c a k p) (Nat.not_le.2 l)

/-- **"While a life is at stake" does so only where every attack on a life has killed**, and every killer's attack was one. -/
theorem stakes_line (among : Case → Prop) (kl : ∀ c, among c → c.killed = true → c.lethal = true) :
    (∀ c, among c → (stakes c ↔ killers c)) ↔ ∀ c, among c → c.lethal = true → c.pardoned = false → c.killed = true := by
  constructor
  · exact fun h c a l p => ((h c a).1 ⟨l, p⟩).1
  · exact fun h c a => ⟨fun ⟨l, p⟩ => ⟨h c a l p, p⟩, fun ⟨k, p⟩ => ⟨kl c a k, p⟩⟩

/-- **It spares every debtor that is no danger to a life.** -/
theorem stakes_spares (c : Case) (n : c.lethal = false) : ¬ stakes c := fun h => by have := h.1; rw [n] at this; cases this

/-! ### What holding does to a debt -/

/-- What is owed after `t` rounds by one that earns `e` a round when it is free to work, all of it collected. -/
def left (held : Bool) (e d : Nat) : Nat → Nat
  | 0 => d
  | t + 1 => left held e d t - if held then 0 else e

/-- **Let go, one that earns anything settles.** -/
theorem free_settles (e d : Nat) (h : 0 < e) : left false e d d = 0 := by
  have : ∀ t, left false e d t = d - t * e := by
    intro t; induction t with
    | zero => simp [left]
    | succ t ih => simp only [left, ih, Nat.succ_mul]; simp; omega
  rw [this]; exact Nat.sub_eq_zero_of_le (Nat.le_mul_of_pos_right d h)

/-- **Held, it never does.** -/
theorem held_never (e d : Nat) : ∀ t, left true e d t = d
  | 0 => rfl
  | t + 1 => by simp [left, held_never e d t]

/-- **Nor, held or not, does one that earns nothing**: there holding costs the victim nothing and brings it nothing. -/
theorem idle_never (held : Bool) (d : Nat) : ∀ t, left held 0 d t = d
  | 0 => rfl
  | t + 1 => by simp [left, idle_never held d t]

end AE.Limit

/-! ## The claim follows the good, in the combined model (#132)

#122 lets a debtor shut its creditor out by lending its place or taking in a partner; #129 found the rule that prevents it. Here the rule joins the model as a layer over it.
* A debtor has a place *free* if it is its own alone and not lent. Whenever an event leaves a debtor without any, the places it had free until then answer for what it owes at that moment, whoever has them next (`after`). A creditor may use such a place on that account, a round for a round, and until it is done the others there give way, as a debtor does.
* *Nothing old changes* while nobody collects in this way: the same verdicts, the same state (`layer_quiet`).
* Lending, taking in a partner and walking away no longer shut the creditor out (`lend_followed`, `admit_followed`, `leave_followed`).
* What a creditor could once collect stays within its reach, less what it has collected, after every history (`cover_kept`).
* Only a place a debtor had free ever comes to answer for its debt (`only_its_own`). -/

namespace AE.Full

variable {R P : Type} [DecidableEq R] [DecidableEq P]

structure Layer (R P : Type) where
  s : St R P
  /-- how much of what the third owes the second the place answers for -/
  lien : P → List R → R → Nat
  /-- the creditors using the place on that account, and whose debt it is -/
  on : P → Option (List R × R)

inductive EvL (R P : Type) where
  | old (e : Ev R P)
  /-- `x` uses `p` for `g`, on account of what `o` owes, though `o` no longer has it free -/
  | follow (x : R) (g : List R) (o : R) (p : P)

def free (s : St R P) (o : R) (q : P) : Prop := s.common q = false ∧ s.owners q = [o] ∧ s.guest q = none

def follows (l : Layer R P) (p : P) : Option (List R) := match l.on p with
  | some (g, o) => if 0 < l.lien p g o ∧ 0 < l.s.due g o then some g else none
  | none => none

/-- The state with those creditors in their turn. -/
def view (l : Layer R P) : St R P := { l.s with turn := fun q => (l.s.turn q).or (follows l q) }

def may (l : Layer R P) (x : R) (g : List R) (o : R) (p : P) : Prop :=
  l.s.common p = false ∧ g ≠ [] ∧ 0 < l.lien p g o ∧ 0 < l.s.due g o ∧ ((view l).turn p = none ∨ (view l).turn p = some g) ∧ ∀ m ∈ g, m = x ∨ l.s.leaves m x = true

open Classical in
/-- What each place answers for once the state has become `s'`. -/
noncomputable def after (l : Layer R P) (s' : St R P) : P → List R → R → Nat := fun q g o =>
  if free l.s o q ∧ ¬ ∃ r, free s' o r then max (l.lien q g o) (s'.due g o) else l.lien q g o

noncomputable def ordinary (l : Layer R P) (e : Ev R P) : Layer R P :=
  let s' := step (view l) e
  ⟨{ s' with turn := fun q => if l.s.turn q = none ∧ follows l q ≠ none then none else s'.turn q }, after l s', fun q => match e with
    | .leave x p => if q = p ∧ onAccount (view l) x p = true then none else l.on q
    | _ => l.on q⟩

open Classical in
noncomputable def stepL (l : Layer R P) : EvL R P → Layer R P
  | .old e => ordinary l e
  | .follow x g o p => if may l x g o p then
      ⟨{ l.s with due := fun k y => if k = g ∧ y = o then l.s.due k y - 1 else l.s.due k y, bad := fun z => if z = x then false else l.s.bad z },
        fun q k y => if q = p ∧ k = g ∧ y = o then l.lien q k y - 1 else l.lien q k y, fun q => if q = p then some (g, o) else l.on q⟩
      else ordinary l (.use x p)

open Classical in
noncomputable def wrongsL (l : Layer R P) : EvL R P → Option (List R)
  | .old e => wrongs (view l) e
  | .follow x g o p => if may l x g o p then none else victims (view l) x p

/-! ### Nothing old changes -/

omit [DecidableEq R] [DecidableEq P] in
theorem view_quiet (l : Layer R P) (h : ∀ q, l.on q = none) : view l = l.s := by
  have : ∀ q, follows l q = none := fun q => by simp [follows, h q]
  simp [view, this]

/-- **While nobody collects by following a good, the model is the old one.** -/
theorem layer_quiet (l : Layer R P) (h : ∀ q, l.on q = none) (e : Ev R P) :
    wrongsL l (.old e) = wrongs l.s e ∧ (stepL l (.old e)).s = step l.s e ∧ ∀ q, (stepL l (.old e)).on q = none := by
  have f : ∀ q, follows l q = none := fun q => by simp [follows, h q]
  refine ⟨by simp [wrongsL, view_quiet l h], by simp [stepL, ordinary, view_quiet l h, f], fun q => ?_⟩
  cases e <;> simp [stepL, ordinary, h q]

/-! ### Nobody is shut out -/

/-- **Whatever leaves a debtor without a free place, the ones it had answer for all it then owes.** -/
theorem shed_answers (l : Layer R P) (e : Ev R P) (g : List R) (o : R) (p : P) (f : free l.s o p) (n : ¬ ∃ r, free (step (view l) e) o r) :
    (step (view l) e).due g o ≤ (stepL l (.old e)).lien p g o := by
  simp only [stepL, ordinary, after, ite_eq_left (And.intro f n)]
  exact Nat.le_max_right _ _

omit [DecidableEq R] [DecidableEq P] in
theorem alone (s : St R P) (o : R) (p : P) (one : ∀ r, free s o r → r = p) (s' : St R P) (c : s'.common = s.common) (np : ¬ free s' o p)
    (same : ∀ r, r ≠ p → s'.owners r = s.owners r ∧ s'.guest r = s.guest r) : ¬ ∃ r, free s' o r := fun ⟨r, a, b, d⟩ => by
  by_cases e : r = p
  · subst e; exact np ⟨a, b, d⟩
  · exact e (one r ⟨by rw [← c]; exact a, by rw [← (same r e).1]; exact b, by rw [← (same r e).2]; exact d⟩)

/-- A creditor `x` of `o`, whose only free place is `p`, on which nobody is collecting. -/
structure Setting (l : Layer R P) (o x : R) (p : P) : Prop where
  f : free l.s o p
  one : ∀ r, free l.s o r → r = p
  t : l.s.turn p = none
  on : l.on p = none
  owed : 0 < l.s.due [x] o

theorem followed (l : Layer R P) (o x : R) (p : P) (k : Setting l o x p) (e : Ev R P) (np : ¬ free (step (view l) e) o p)
    (same : ∀ r, r ≠ p → (step (view l) e).owners r = l.s.owners r ∧ (step (view l) e).guest r = l.s.guest r)
    (d : (step (view l) e).due [x] o = l.s.due [x] o) (t : (step (view l) e).turn p = none) (o' : (stepL l (.old e)).on p = none) :
    may (stepL l (.old e)) x [x] o p := by
  have a := shed_answers l e [x] o p k.f (alone l.s o p k.one _ rfl np same)
  have w := k.owed
  refine ⟨k.f.1, by simp, by omega, ?_, Or.inl ?_, by simp⟩
  · change 0 < (step (view l) e).due [x] o; omega
  · have : follows (stepL l (.old e)) p = none := by simp [follows, o']
    simp only [view, this, Option.or_none]
    simp only [stepL, ordinary, t]; split <;> rfl

/-- **Lending the place doesn't shut the creditor out,** -/
theorem lend_followed (l : Layer R P) (o x y : R) (p : P) (k : Setting l o x p) (ne : y ≠ o) : may (stepL l (.old (.lend o y p))) x [x] o p := by
  have f : follows l p = none := by simp [follows, k.on]
  refine followed l o x p k _ ?_ ?_ ?_ ?_ ?_
  · intro h
    have := h.2.2
    simp [step, view, k.f.2.1, k.f.2.2, k.t, f, ne] at this
  · intro r n; simp [step, view, n]
  · simp [step, view, adds, pays, wrongs]
  · simp [step, view, k.t, f]
  · simp [stepL, ordinary, k.on]

/-- **nor does taking in a partner,** -/
theorem admit_followed (l : Layer R P) (o x y : R) (p : P) (k : Setting l o x p) (ne : y ≠ o) : may (stepL l (.old (.admit o [o] y p))) x [x] o p := by
  have f : follows l p = none := by simp [follows, k.on]
  refine followed l o x p k _ ?_ ?_ ?_ ?_ ?_
  · intro h
    have := h.2.1
    simp [step, view, signedBy, k.f.2.1, k.f.2.2, k.t, f, ne] at this
  · intro r n; simp [step, view, n]
  · simp [step, view, adds, pays, wrongs]
  · simp [step, view, k.t, f]
  · simp [stepL, ordinary, k.on]

/-- **nor walking away from it**: whoever takes it up takes it with the claim. -/
theorem leave_followed (l : Layer R P) (o x : R) (p : P) (k : Setting l o x p) : may (stepL l (.old (.leave o p))) x [x] o p := by
  have f : follows l p = none := by simp [follows, k.on]
  refine followed l o x p k _ ?_ ?_ ?_ ?_ ?_
  · intro h
    have := h.2.1
    simp [step, view, onAccount, k.f.2.1, k.f.2.2, k.t, f] at this
  · intro r n; simp [step, view, n]
  · simp [step, view, adds, pays, wrongs]
  · simp [step, view, k.f.2.1]
  · simp [stepL, ordinary, k.on]

/-! ### After every history -/

/-- `n` rounds of what `o` owes `g` are within reach. -/
def Cover (l : Layer R P) (g : List R) (o : R) (n : Nat) : Prop := n ≤ l.s.due g o ∧ ((∃ q, free l.s o q) ∨ ∃ q, n ≤ l.lien q g o)

open Classical in
/-- What an event collects of it. -/
noncomputable def got (l : Layer R P) (g : List R) (o : R) : EvL R P → Nat
  | .old e => pays (view l) e g o
  | .follow x k y p => if may l x k y p then (if g = k ∧ o = y then 1 else 0) else 0

theorem cover_ordinary (l : Layer R P) (g : List R) (o : R) (n : Nat) (c : Cover l g o n) (e : Ev R P) : Cover (ordinary l e) g o (n - pays (view l) e g o) := by
  have d : n - pays (view l) e g o ≤ (step (view l) e).due g o := by
    have := c.1
    change _ ≤ l.s.due g o + _ - _
    omega
  refine ⟨d, ?_⟩
  by_cases h : ∃ r, free (step (view l) e) o r
  · exact Or.inl h
  · right
    rcases c.2 with ⟨q, f⟩ | ⟨q, m⟩
    · exact ⟨q, Nat.le_trans d (shed_answers l e g o q f h)⟩
    · refine ⟨q, ?_⟩
      have : l.lien q g o ≤ after l (step (view l) e) q g o := by unfold after; split <;> omega
      exact Nat.le_trans (Nat.le_trans (Nat.sub_le _ _) m) this

/-- **No event puts any of it out of reach**: what is no longer there to collect has been collected. -/
theorem cover_step (l : Layer R P) (g : List R) (o : R) (n : Nat) (c : Cover l g o n) (e : EvL R P) : Cover (stepL l e) g o (n - got l g o e) := by
  cases e with
  | old e => exact cover_ordinary l g o n c e
  | follow x k y p =>
    simp only [stepL, got]
    split
    · obtain ⟨a, b⟩ := c
      refine ⟨?_, b.imp (fun h => h) fun ⟨q, m⟩ => ⟨q, ?_⟩⟩
      · simp only; split <;> omega
      · simp only
        by_cases e : g = k ∧ o = y
        · simp only [e, and_self, and_true, ite_true]; rw [e.1, e.2] at m; split <;> omega
        · simp only [e, and_false, ite_false]; omega
    · exact cover_ordinary l g o n c (.use x p)

noncomputable def run (l : Layer R P) : List (EvL R P) → Layer R P
  | [] => l
  | e :: h => stepL (run l h) e

noncomputable def collected (l : Layer R P) (g : List R) (o : R) : List (EvL R P) → Nat
  | [] => 0
  | e :: h => collected l g o h + got (run l h) g o e

/-- **After every history** (newest event first). -/
theorem cover_kept (l : Layer R P) (g : List R) (o : R) (n : Nat) (c : Cover l g o n) : ∀ h : List (EvL R P), Cover (run l h) g o (n - collected l g o h)
  | [] => c
  | e :: h => by
    have := cover_step _ g o _ (cover_kept l g o n c h) e
    rwa [Nat.sub_sub] at this

/-- **Only a place the debtor had free comes to answer for its debt.** -/
theorem only_its_own (l : Layer R P) (e : EvL R P) (q : P) (g : List R) (o : R) (m : l.lien q g o < (stepL l e).lien q g o) : free l.s o q := by
  have a : ∀ s', l.lien q g o < after l s' q g o → free l.s o q := by
    intro s' m
    unfold after at m
    split at m
    · next c => exact c.1
    · exact absurd m (Nat.lt_irrefl _)
  cases e with
  | old e => exact a _ m
  | follow x k y p =>
    simp only [stepL] at m
    split at m
    · simp only at m; split at m <;> omega
    · exact a _ m

end AE.Full

/-! ## The cap on losses that could have been averted (#133)

#123 left C12 open for losses. The author adopts the cap: owed is the lesser of the loss and what averting it would have cost.
* A victim bears nothing exactly when it chose what loses least (`cap_least`), and one that averts when that is cheaper, and only then, never bears anything (`prudent_free`).
* If the whole is owed whatever it does, the victim bears nothing either way, so more may be lost than need be (`whole_wastes`).
* What averting would have cost is taken as the victim could tell it (R25): the less it could tell, the more it is owed (`told_cap`), and where it could tell of no way to avert, the whole (`no_way`). -/

namespace AE.Causes

/-- What is lost in all: the loss, or what averting it cost. -/
def lost (averts : Bool) (l c : Nat) : Nat := if averts then c else l

/-- What the victim bears under the cap. -/
def capped (averts : Bool) (l c : Nat) : Nat := lost averts l c - owes true l c

/-- **It bears nothing exactly when it chose what loses least.** -/
theorem cap_least (averts : Bool) (l c : Nat) : capped averts l c = 0 ↔ lost averts l c = min l c := by
  cases averts <;> simp [capped, lost, owes] <;> omega

theorem prudent_free (l c : Nat) : capped (decide (c < l)) l c = 0 := by
  by_cases h : c < l <;> simp [capped, lost, owes, h] <;> omega

/-- **If all of it is owed whatever the victim does, it loses nothing by letting the loss grow.** -/
theorem whole_wastes (l c : Nat) (h : c < l) : (∀ a, lost a l c - lost a l c = 0) ∧ lost true l c < lost false l c := ⟨fun _ => Nat.sub_self _, h⟩

/-- **The less it could tell, the more it is owed**: `t` is the least cost it could tell of. -/
theorem told_cap (l c t : Nat) (h : c ≤ t) : owes true l c ≤ owes true l t := by simp [owes]; omega

theorem no_way (l t : Nat) (h : l ≤ t) : owes true l t = l := by simp [owes]; omega

end AE.Causes

/-! ## When might a use be only paused? (#134)

F11 says that any use might be. That is too much. Say in which rounds the user could still be at it, so far as others can tell (`can`).
* Title lasts at a moment exactly if some use that fits what was seen has rounds to come (`lasts_iff`), and that is so exactly if the user could be at it again (`able_iff`). So F11 is needed only for a user that could come back, and only that is needed.
* It fails for a user that is gone for good, or can do no more: the thing is open unless it was handed on before (`gone_opens`). The same holds for an attack: an attacker known to be unable to attack again may not be held.
* It fails for a use whose end was fixed and known: a plan everyone knows is such a `can`. A plan nobody else can tell of doesn't count: a rule that can't look at it and never cuts a plan short never opens the thing (`plan_unseen`). -/

namespace AE.Pause

/-- **Title lasts exactly where a use with rounds to come can't be ruled out.** -/
theorem lasts_iff (possible : Use → Prop) (u : Use) (t : Nat) :
    (∀ O, Seen O → Finishes possible O → ¬ O u t) ↔ ∃ v, possible v ∧ Agree u v t ∧ ToCome v t := by
  constructor
  · intro h
    refine Classical.byContradiction fun n => h (over possible) (pause_fixed possible).1 (pause_fixed possible).2.1 ?_
    exact fun v p a c => n ⟨v, p, a, c⟩
  · intro ⟨v, p, a, c⟩ O s f o
    exact f v t p c ((s u v t a).1 o)

/-- The uses of one that could be at it only in the rounds `can`. -/
def Within (can : Nat → Prop) : Use → Prop := fun v => ∀ s, v s → can s

/-- **That is so exactly if the user could be at it again.** -/
theorem able_iff (can : Nat → Prop) (u : Use) (p : Within can u) (t : Nat) :
    (∀ O, Seen O → Finishes (Within can) O → ¬ O u t) ↔ ∃ s, t ≤ s ∧ can s := by
  rw [lasts_iff]
  constructor
  · exact fun ⟨v, q, _, s, l, h⟩ => ⟨s, l, q s h⟩
  · intro ⟨s, l, c⟩
    refine ⟨fun r => u r ∨ r = s, fun r h => h.elim (p r) fun e => e ▸ c, fun r m => ⟨Or.inl, fun h => h.elim id fun e => ?_⟩, s, l, Or.inr rfl⟩
    omega

/-- **Once the user is gone for good, the thing is open.** -/
theorem gone_opens (can : Nat → Prop) (u : Use) (t : Nat) (gone : ∀ s, t ≤ s → ¬ can s) : ∃ O, Seen O ∧ Finishes (Within can) O ∧ O u t :=
  ⟨over (Within can), (pause_fixed _).1, (pause_fixed _).2.1, fun _ q _ ⟨s, l, h⟩ => gone s l (q s h)⟩

/-- **A plan nobody else can tell of ends nothing**: `O k` is the rule for one that means to stop at `k`. -/
theorem plan_unseen (O : Nat → Rule) (hidden : ∀ k k' u t, O k u t ↔ O k' u t) (finishes : ∀ k u t, (∃ s, t ≤ s ∧ s < k) → ¬ O k u t) (k : Nat) (u : Use) (t : Nat) : ¬ O k u t :=
  fun o => finishes (t + 1) u t ⟨t, Nat.le_refl _, Nat.lt_succ_self _⟩ ((hidden k (t + 1) u t).1 o)

end AE.Pause

/-! ## Who may let a held attacker go (#135)

The author's decision: an attacker held for an attack on a life (#131) is let go only if that puts nobody else at risk without warning. `agrees y`: `y` agrees to it; `danger y`: the attack, if it goes on, may be on `y`; `warned y`: it would show beforehand, so that `y` could answer it.
* If nobody is to be exposed unwarned against its will, and nothing else is to stand in the way of the victim's pardon, one rule is left (`release_fixed`).
* The victim's word is then enough exactly where everyone else in danger is warned or agrees (`victim_enough`); where every further attack shows beforehand it always is (`all_warned`), and that is the engine's rule.
* One robot in danger, unwarned and unwilling, keeps it held (`one_holds`). -/

namespace AE.Release

variable {R : Type}

/-- Everyone else in danger is warned or agrees. -/
def covered (v : R) (agrees danger warned : R → Prop) : Prop := ∀ y, y ≠ v → danger y → warned y ∨ agrees y

def goes (v : R) (agrees danger warned : R → Prop) : Prop := agrees v ∧ covered v agrees danger warned

/-- **One rule is left.** `L`: whether it is let go. -/
theorem release_fixed (v : R) (danger warned : R → Prop) (L : (R → Prop) → Prop)
    (pardon : ∀ agrees, L agrees → agrees v) (safe : ∀ agrees, L agrees → ∀ y, y ≠ v → danger y → ¬ warned y → agrees y)
    (tight : ∀ agrees, agrees v → (∀ y, y ≠ v → danger y → ¬ warned y → agrees y) → L agrees) (agrees : R → Prop) :
    L agrees ↔ goes v agrees danger warned := by
  constructor
  · exact fun l => ⟨pardon _ l, fun y n d => (Classical.em (warned y)).imp id (safe _ l y n d)⟩
  · exact fun ⟨a, c⟩ => tight _ a fun y n d w => (c y n d).resolve_left w

theorem victim_enough (v : R) (agrees danger warned : R → Prop) : (agrees v → goes v agrees danger warned) ↔ (agrees v → covered v agrees danger warned) :=
  ⟨fun h a => (h a).2, fun h a => ⟨a, h a⟩⟩

theorem all_warned (v : R) (agrees danger warned : R → Prop) (w : ∀ y, warned y) : goes v agrees danger warned ↔ agrees v :=
  ⟨And.left, fun a => ⟨a, fun y _ _ => Or.inl (w y)⟩⟩

theorem one_holds (v y : R) (agrees danger warned : R → Prop) (n : y ≠ v) (d : danger y) (w : ¬ warned y) (a : ¬ agrees y) : ¬ goes v agrees danger warned :=
  fun h => (h.2 y n d).elim w a

end AE.Release

/-! ## Several creditors, and a debtor that uses up its goods (#136)

#129 has one creditor. Let claims `d 0`, `d 1`, … come one after another on goods worth `a` in all, and say what each gets.
* If all that is there is given, up to what is claimed, and a later claim never changes what an earlier one gets, each gets what those before it leave (`in_turn`, `turn_unique`). A later wrong is no act of the earlier creditor's, so it can't cost it anything.
* Sharing alike lets it (`alike_shifts`): two equal claims on goods that cover one, and the first loses half when the second comes.
* The order survives any deal: what all can reach together never falls (`never_lost`, #129), and no one's turn yields less from more (`more_no_less`).
* A debtor that uses up `n` of its goods costs its creditors just what would have gone along had it given them away (`spoil_passes`), and nothing if what it keeps covers the debt (`spoil_free`). The debt stands as it was, so nothing is added to it: what the creditor can do is stop it. -/

namespace AE.Turns

def sum (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sum d n + d n

def share (a : Nat) (d : Nat → Nat) (i : Nat) : Nat := min (d i) (a - sum d i)

/-- **Together they get all there is, up to what they claim.** -/
theorem in_turn (a : Nat) (d : Nat → Nat) : ∀ n, sum (share a d) n = min a (sum d n)
  | 0 => by simp [sum]
  | n + 1 => by simp only [sum, in_turn a d n, share]; omega

theorem sum_same (f g : Nat → Nat) : ∀ n, (∀ i, i < n → f i = g i) → sum f n = sum g n
  | 0, _ => rfl
  | n + 1, h => by simp only [sum]; rw [sum_same f g n fun i l => h i (Nat.lt_succ_of_lt l), h n (Nat.lt_succ_self n)]

/-- **And no other division does so while later claims leave the earlier alone.** `S n i`: what claim `i` gets when there are `n`. -/
theorem turn_unique (a : Nat) (d : Nat → Nat) (S : Nat → Nat → Nat) (all : ∀ n, sum (S n) n = min a (sum d n)) (later : ∀ n i, i < n → S (n + 1) i = S n i) :
    ∀ n i, i < n → S n i = share a d i := by
  have own : ∀ i, S (i + 1) i = share a d i := by
    intro i
    have x := all (i + 1); have y := all i
    simp only [sum] at x
    rw [sum_same _ (S i) i fun j l => later i j l] at x
    unfold share; omega
  intro n
  induction n with
  | zero => exact fun i l => absurd l (Nat.not_lt_zero i)
  | succ n ih =>
    intro i l
    by_cases e : i = n
    · subst e; exact own i
    · rw [later n i (by omega)]; exact ih i (by omega)

/-- **Sharing alike takes from the first when the second comes.** -/
theorem alike_shifts (S : Nat → Nat → Nat) (all : ∀ n, sum (S n) n = min 2 (sum (fun _ => 2) n)) (alike : S 2 0 = S 2 1) : S 2 0 < S 1 0 := by
  have x := all 1; have y := all 2
  simp [sum] at x y; omega

theorem more_no_less (a b : Nat) (d : Nat → Nat) (i : Nat) (h : a ≤ b) : share a d i ≤ share b d i := by unfold share; omega

end AE.Turns

namespace AE.Follow

/-- **What using up `n` costs the creditors is what would have gone along with it.** -/
theorem spoil_passes (b a n : Nat) (h : n ≤ a) : reach b a - reach b (a - n) = passes b a n := by unfold passes reach; omega

theorem spoil_free (b a n : Nat) (h : b ≤ a - n) : reach b (a - n) = reach b a := by unfold reach; omega

end AE.Follow

/-! ## An owner gone without a will (#137)

A thing's owner is gone for good, so the ground of #125 no longer keeps the thing (`gone_opens`, #134). Who may use it? `V will kin x`: whether `x` may, where the owner named `will` while it could, and `kin` is whoever stands closest to it.
* A rule that turns on acts and not on circumstances (R31), treats alike those whom no act tells apart, and forbids nothing to everyone (R30) leaves a thing with no will open to all (`no_will_open`): the first to use it has it, with the claims on it (`leave_followed`, #132).
* A rule that gives it to the next of kin meets the rest and fails only R31 (`kin_fails`).
* Where there is a will, everyone but the named one is treated alike (`others_alike`): so either it alone may use the thing, or all may, or all but it. Naming somebody is an act, so a rule may honour it. Nothing here says it must. -/

namespace AE.Estate

variable {R : Type} [DecidableEq R]

abbrev Rule (R : Type) := Option R → Option R → R → Prop

/-- R31: the next of kin makes no difference. -/
def Acts (V : Rule R) : Prop := ∀ w k k' x, V w k x ↔ V w k' x

/-- Names make no difference. -/
def Alike (V : Rule R) : Prop := ∀ f : R → R, (∀ a b, f a = f b → a = b) → ∀ w k x, V (w.map f) (k.map f) (f x) ↔ V w k x

/-- R30: the thing isn't closed to everyone. -/
def Used (V : Rule R) : Prop := ∀ w k, ∃ x, V w k x

def swap (a b x : R) : R := if x = a then b else if x = b then a else x

theorem swap_inj (a b : R) : ∀ x y, swap a b x = swap a b y → x = y := by
  intro x y h
  unfold swap at h
  split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> simp_all

/-- **Without a will it is open to all.** -/
theorem no_will_open (V : Rule R) (acts : Acts V) (alike : Alike V) (used : Used V) (k : Option R) (x : R) : V none k x := by
  obtain ⟨y, h⟩ := used none none
  have := (alike (swap y x) (swap_inj y x) none none y).2 h
  rw [acts none k none]
  simpa [swap] using this

omit [DecidableEq R] in
/-- **The next of kin has it only by a rule that looks at circumstances.** -/
theorem kin_fails (a b : R) (n : a ≠ b) : ∃ V : Rule R, Alike V ∧ Used V ∧ ¬ Acts V := by
  refine ⟨fun w k x => w = some x ∨ (w = none ∧ (k = some x ∨ k = none)), ?_, ?_, ?_⟩
  · intro f inj w k x
    have e : ∀ o : Option R, o.map f = some (f x) ↔ o = some x := by
      intro o; cases o with
      | none => simp
      | some z => exact ⟨fun h => by rw [inj z x (by simpa using h)], fun h => by rw [h]; rfl⟩
    simp only [e, Option.map_eq_none_iff]
  · intro w k
    cases w with
    | some z => exact ⟨z, Or.inl rfl⟩
    | none => cases k with
      | some z => exact ⟨z, Or.inr ⟨rfl, Or.inl rfl⟩⟩
      | none => exact ⟨a, Or.inr ⟨rfl, Or.inr rfl⟩⟩
  · intro acts
    have := (acts none (some a) (some b) a).1 (Or.inr ⟨rfl, Or.inl rfl⟩)
    simp [Ne.symm n] at this

/-- **A will tells only the named one apart.** -/
theorem others_alike (V : Rule R) (acts : Acts V) (alike : Alike V) (h x y : R) (a : x ≠ h) (b : y ≠ h) (k : Option R) : V (some h) k x ↔ V (some h) k y := by
  have := alike (swap x y) (swap_inj x y) (some h) none x
  simp only [Option.map, swap, Ne.symm a, Ne.symm b, ite_true, ite_false] at this
  rw [acts _ k none x, acts _ k none y]
  exact this.symm

end AE.Estate

/-! ## Who provides for a newcomer (#138)

What arguing uses up needs a reserve, one unit fewer than there are robots (#65), so each arrival calls for one more, and criticism 12 asks at whose cost. Count what each robot has title to, before (`f`) and after (`g`).
* If the unit is to come from somebody and nobody's title is to shrink by another's act, it comes from whoever made the newcomer (`maker_supplies`); otherwise someone who did nothing loses by it (`else_shifts`). It is #124's argument, for a cost instead of a loss.
* If every maker adds a unit for each it makes, the reserve is never too small, however many come (`reserve_kept`); if one doesn't, it can be (`reserve_short`).
* *Too little for all.* If what there is goes to claims in turn, a later arrival never takes from an earlier one, and no other full division has that (`turn_unique`, #136). So rights needn't shift with numbers there either. The price: late arrivals may get nothing. -/

namespace AE.Newcomer

variable {R : Type}

theorem maker_supplies (m : R) (l : List R) (f g : R → Nat) (gone : AE.Bear.total (m :: l) g + 1 = AE.Bear.total (m :: l) f) (others : ∀ y ∈ l, g y = f y) : g m + 1 = f m :=
  AE.Bear.falls_on_doer m l f g 1 gone others

theorem else_shifts (m : R) (l : List R) (f g : R → Nat) (gone : AE.Bear.total (m :: l) g + 1 = AE.Bear.total (m :: l) f) (less : f m < g m + 1) : ∃ y ∈ l, g y < f y :=
  AE.Bear.else_innocent m l f g 1 gone less

/-- The robots and the reserve after some arrivals; `true`: its maker added a unit. -/
def world (n r : Nat) : List Bool → Nat × Nat
  | [] => (n, r)
  | b :: h => ((world n r h).1 + 1, (world n r h).2 + if b then 1 else 0)

/-- **The reserve keeps up with any number of arrivals.** -/
theorem reserve_kept (n r : Nat) (s : n ≤ r + 1) : ∀ h : List Bool, (∀ b ∈ h, b = true) → (world n r h).1 ≤ (world n r h).2 + 1
  | [], _ => s
  | b :: h, a => by
    have := reserve_kept n r s h fun c m => a c (List.mem_cons_of_mem _ m)
    have e := a b (List.mem_cons_self ..)
    simp only [world, e, ite_true]; omega

theorem reserve_short (n : Nat) : ¬ (world (n + 1) n [false]).1 ≤ (world (n + 1) n [false]).2 + 1 := by simp [world]

end AE.Newcomer

/-! ## Those who never argue (#139)

The usual reply to criticism 9 is that the premises are silent about those who never argue, and don't license harming them. Is that so? `argues w y`: in situation `w`, `y` argues at some time; `known w`: others can't rule `w` out. `P y`: the rule protects `y`'s body for its own sake.
* If all who may turn out to argue are protected and nothing is forbidden idly (R30), a robot is protected exactly if others can't rule out that it will argue (`protected_iff`). So whoever sleeps, is ill or is still growing is covered, by doubt alone (`doubt_covers`), and the more is known the fewer are (`known_fewer`).
* One that everyone knows will never argue is not, and under R30 a rule may not protect it for its own sake (`never_unprotected`). So the premises aren't silent: they permit what the critic objects to, unless it wrongs somebody else.
* Without R30 they are silent: protecting everyone passes as well (`silent_without`).
* What someone else's standing use needs, such as care, stays protected on that robot's account (`bars_fixed`, #112). -/

namespace AE.Silent

variable {R W : Type}

def might (argues : W → R → Prop) (known : W → Prop) (y : R) : Prop := ∃ w, known w ∧ argues w y

/-- Whoever may turn out to argue is protected. -/
def Safe (argues : W → R → Prop) (known : W → Prop) (P : R → Prop) : Prop := ∀ y, might argues known y → P y

/-- R30: nobody is protected for its own sake whom no condition asks for. -/
def Tight (argues : W → R → Prop) (known : W → Prop) (P : R → Prop) : Prop := ∀ y, P y → might argues known y

theorem protected_iff (argues : W → R → Prop) (known : W → Prop) (P : R → Prop) (s : Safe argues known P) (t : Tight argues known P) (y : R) : P y ↔ ∃ w, known w ∧ argues w y := ⟨t y, s y⟩

theorem doubt_covers (argues : W → R → Prop) (known : W → Prop) (P : R → Prop) (s : Safe argues known P) (y : R) (w : W) (k : known w) (a : argues w y) : P y := s y ⟨w, k, a⟩

theorem known_fewer (argues : W → R → Prop) (known less : W → Prop) (h : ∀ w, less w → known w) (y : R) (m : might argues less y) : might argues known y := m.imp fun w a => ⟨h w a.1, a.2⟩

theorem never_unprotected (argues : W → R → Prop) (known : W → Prop) (P : R → Prop) (t : Tight argues known P) (y : R) (n : ∀ w, known w → ¬ argues w y) : ¬ P y :=
  fun p => let ⟨w, k, a⟩ := t y p; n w k a

theorem silent_without (argues : W → R → Prop) (known : W → Prop) (y : R) (n : ∀ w, known w → ¬ argues w y) : ∃ P Q : R → Prop, Safe argues known P ∧ Safe argues known Q ∧ P y ∧ ¬ Q y :=
  ⟨fun _ => True, might argues known, fun _ _ => trivial, fun _ m => m, trivial, fun ⟨w, k, a⟩ => n w k a⟩

end AE.Silent

/-! ## The last open room (#140)

One room must stay open to all (#62). In a world whose rooms are all taken, whose taking broke that? `t r` is the round
in which room `r` was taken, if it was; no two rooms are taken at once. -/

namespace AE.Last

variable {R : Type}

/-- Room `r` was taken when no other was open. -/
def Shut (t : R → Option Nat) (r : R) : Prop :=
  ∃ n, t r = some n ∧ ∀ s, s ≠ r → ∃ m, t s = some m ∧ m < n

/-- While a room is open, no taking has shut the last one. -/
theorem open_none (t : R → Option Nat) (o : R) (ho : t o = none) (r : R) : ¬ Shut t r := by
  rintro ⟨n, hr, h⟩
  have hne : o ≠ r := by
    intro e
    rw [e, hr] at ho
    cases ho
  obtain ⟨m, hm, _⟩ := h o hne
  rw [ho] at hm
  cases hm

/-- At most one taking did. -/
theorem one_shuts (t : R → Option Nat) (r s : R) (hr : Shut t r) (hs : Shut t s) : r = s := by
  obtain ⟨n, hn, h⟩ := hr
  obtain ⟨m, hm, k⟩ := hs
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨m', hm', hlt⟩ := h s (fun e => hne e.symm)
  obtain ⟨n', hn', hlt'⟩ := k r hne
  rw [hm] at hm'
  rw [hn] at hn'
  cases hm'
  cases hn'
  omega

theorem latest (f : R → Nat) (l : List R) (hl : l ≠ []) : ∃ r, r ∈ l ∧ ∀ s, s ∈ l → f s ≤ f r := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    by_cases h : l = []
    · subst h
      exact ⟨a, by simp, by simp⟩
    · obtain ⟨r, hr, hm⟩ := ih h
      by_cases c : f a ≤ f r
      · refine ⟨r, List.mem_cons_of_mem _ hr, fun s hs => ?_⟩
        cases List.mem_cons.mp hs with
        | inl e => rw [e]; exact c
        | inr e => exact hm s e
      · refine ⟨a, by simp, fun s hs => ?_⟩
        cases List.mem_cons.mp hs with
        | inl e => rw [e]; exact Nat.le_refl _
        | inr e => have := hm s e; omega

/-- With every room taken, some taking did: the latest. -/
theorem last_shuts (f : R → Nat) (inj : ∀ r s, f r = f s → r = s) (rooms : List R) (hne : rooms ≠ [])
    (all : ∀ r, r ∈ rooms) : ∃ r, Shut (fun x => some (f x)) r := by
  obtain ⟨r, _, h⟩ := latest f rooms hne
  refine ⟨r, f r, rfl, fun s hs => ⟨f s, rfl, ?_⟩⟩
  have := h s (all s)
  have : f s ≠ f r := fun e => hs (inj s r e)
  omega

/-- Opening that room again puts everything right, and no earlier holder gives up anything. -/
theorem undone [DecidableEq R] (t : R → Option Nat) (r : R) :
    (∀ s, ¬ Shut (fun x => if x = r then none else t x) s) ∧
      ∀ s, s ≠ r → (if s = r then none else t s) = t s :=
  ⟨fun s => open_none _ r (by simp) s, fun s hs => by simp [hs]⟩

/-- Where the order is lost, a rule that treats the rooms alike names all of them or none. -/
theorem untold_order [DecidableEq R] (P : R → Prop)
    (alike : ∀ σ : R → R, (∀ x, σ (σ x) = x) → ∀ x, P (σ x) ↔ P x) (r s : R) : P r ↔ P s := by
  have h := alike (fun x => if x = r then s else if x = s then r else x) (by
    intro x
    by_cases a : x = r
    · by_cases b : s = r <;> simp [a, b]
    · by_cases b : x = s <;> simp [a, b]) s
  by_cases b : s = r
  · rw [b]
  · simpa [b] using h

end AE.Last

/-! ## R27 and R30 kept to goods (#141)

`need y`: some condition asks that `y` be shut to others. `from_ y`: somebody could argue from `y`. `shut y`: the rule forbids `y` to others.
A thing is a body or a good. -/

namespace AE.Scope

variable {R G : Type}

/-- R30 over a kind of thing: nothing is shut that no condition asks for. -/
def Tight {T : Type} (need shut : T → Prop) : Prop := ∀ y, shut y → need y

/-- R27 over a kind of thing: what somebody could argue from is shut only where a condition asks for it. -/
def Yields {T : Type} (from_ need shut : T → Prop) : Prop := ∀ y, from_ y → shut y → need y

/-- **R27 does over bodies what R30 does**: a body somebody could argue from, and that no condition protects, is open to all. -/
theorem public_exposes (from_ need shut : R → Prop) (p : Yields from_ need shut) (y : R) (f : from_ y) (n : ¬ need y) : ¬ shut y :=
  fun s => n (p y f s)

/-- **Both kept to goods, a rule may protect any body besides those it must**, and its goods are as before. -/
theorem bodies_free (needB : R → Prop) (needG : G → Prop) (Q : R → Prop) (sub : ∀ y, needB y → Q y) :
    ∃ shut : Sum R G → Prop, (∀ y, needB y → shut (.inl y)) ∧ (∀ g, needG g → shut (.inr g)) ∧
      Tight needG (fun g => shut (.inr g)) ∧ ∀ y, shut (.inl y) ↔ Q y :=
  ⟨fun | .inl y => Q y | .inr g => needG g, sub, fun _ h => h, fun _ h => h, fun _ => Iff.rfl⟩

/-- **The goods don't notice**: any two rules that meet the conditions and are tight over goods shut the same goods. -/
theorem goods_same (needG : G → Prop) (shut shut' : Sum R G → Prop) (a : ∀ g, needG g → shut (.inr g)) (a' : ∀ g, needG g → shut' (.inr g))
    (t : Tight needG fun g => shut (.inr g)) (t' : Tight needG fun g => shut' (.inr g)) (g : G) : shut (.inr g) ↔ shut' (.inr g) :=
  ⟨fun h => a' g (t g h), fun h => a g (t' g h)⟩

end AE.Scope

/-! ## Uniqueness where histories record more than holding (#142)

A round may record anything: who holds the thing, who is in need, who agrees to what. `b u` is the robot whose claim begins with round `u`, if one does;
`e x v u` says that `x`'s claim ends with round `u`, coming after `v`. Together they are an *account* of claims. For each account the self-application test
and fresh start leave one verdict (`one_each`), which some standard gives (`each_meets`). So the theorem picks no account. Lists are newest first. -/

namespace AE.Records

section
variable {U R : Type} (b : U → Option R) (e : R → U → U → Prop)

def EndsAt (x : R) (u : U) (h : List U) : Prop := ∃ v, h.head? = some v ∧ e x v u

open Classical in
/-- Whose the thing is: the claim that stands, or else the one that begins now. -/
noncomputable def owner : List U → Option R
  | [] => none
  | u :: h => match owner h with
    | none => b u
    | some x => if EndsAt e x u h then b u else some x

/-- `x`'s claim ended in one of the last `n` rounds. -/
def gone (x : R) : List U → Nat → Prop
  | _, 0 => False
  | [], _ + 1 => False
  | u :: h, n + 1 => EndsAt e x u h ∨ gone x h n

def Begun (q : List U) (n : Nat) (y : R) : Prop := ∃ u, q[n]? = some u ∧ b u = some y

/-- A counted dialogue of `y`, begun `n` rounds back, stands at the point `k` rounds back. -/
def cov (q : List U) (C : Nat → Prop) (k : Nat) (y : R) : Prop :=
  ∃ n, C n ∧ k ≤ n ∧ Begun b q n y ∧ ¬ gone e y (q.drop k) (n - k)

/-- The self-application test: whoever's claim begins in the first round is covered, alone, until it ends. -/
def Test (sel : List U → Nat → Prop) : Prop :=
  ∀ l d x, b d = some x → ∀ k, k ≤ l.length → ¬ gone e x ((l ++ [d]).drop k) (l.length - k) →
    ∀ y, cov b e (l ++ [d]) (sel (l ++ [d])) k y ↔ y = x

/-- Fresh start: once every counted claim from before `c` has ended by `c`, all goes on as if the history began there. -/
def Fresh (sel : List U → Nat → Prop) : Prop :=
  ∀ a c h, h ≠ [] →
    (∀ n y, a.length < n → sel (a ++ c :: h) n → Begun b (a ++ c :: h) n y → gone e y (c :: h) (n - a.length)) →
    ∀ k, k ≤ a.length → ∀ y, cov b e (a ++ c :: h) (sel (a ++ c :: h)) k y ↔ cov b e (a ++ [c]) (sel (a ++ [c])) k y

theorem owner_none (u : U) (h : List U) (o : owner b e h = none) : owner b e (u :: h) = b u := by
  simp [owner, o]

theorem owner_ends (u : U) (h : List U) (x : R) (o : owner b e h = some x) (n : EndsAt e x u h) : owner b e (u :: h) = b u := by
  simp [owner, o, n]

theorem owner_stays (u : U) (h : List U) (x : R) (o : owner b e h = some x) (n : ¬ EndsAt e x u h) : owner b e (u :: h) = some x := by
  simp [owner, o, n]

/-- What came before a fresh start doesn't matter after it. -/
theorem owner_app (c : U) (h : List U) (f : owner b e (c :: h) = b c) : ∀ a : List U, owner b e (a ++ c :: h) = owner b e (a ++ [c]) := by
  intro a
  induction a with
  | nil => rw [List.nil_append, List.nil_append, f]; rfl
  | cons u a ih =>
    have hd : ∀ x, EndsAt e x u (a ++ c :: h) ↔ EndsAt e x u (a ++ [c]) := by
      intro x; cases a <;> simp [EndsAt]
    simp only [List.cons_append, owner, ih]
    cases owner b e (a ++ [c]) with
    | none => rfl
    | some x => by_cases z : EndsAt e x u (a ++ [c]) <;> simp [z, (hd x)]

theorem owner_keep (x : R) : ∀ (n : Nat) (h : List U), owner b e (h.drop n) = some x → ¬ gone e x h n → owner b e h = some x := by
  intro n
  induction n with
  | zero => intro h o _; simpa using o
  | succ n ih =>
    intro h o g
    cases h with
    | nil => simpa using o
    | cons u h =>
      simp only [gone, not_or] at g
      exact owner_stays b e u h x (ih h (by simpa using o) g.2) g.1

/-- Whoever owns the thing began a claim that hasn't ended. -/
theorem owner_began (y : R) : ∀ h : List U, owner b e h = some y → ∃ n u, h[n]? = some u ∧ b u = some y ∧ owner b e (h.drop n) = some y ∧ ¬ gone e y h n := by
  intro h
  induction h with
  | nil => intro o; cases o
  | cons u h ih =>
    intro o
    cases p : owner b e h with
    | none => exact ⟨0, u, rfl, by rw [← owner_none b e u h p]; exact o, o, by simp [gone]⟩
    | some x =>
      by_cases q : EndsAt e x u h
      · exact ⟨0, u, rfl, by rw [← owner_ends b e u h x p q]; exact o, o, by simp [gone]⟩
      · rw [owner_stays b e u h x p q] at o
        cases o
        obtain ⟨n, w, h1, h2, h3, h4⟩ := ih p
        exact ⟨n + 1, w, by simpa using h1, h2, by simpa using h3, by simp only [gone, not_or]; exact ⟨q, h4⟩⟩

/-- **One verdict for each account.** -/
theorem one_each (sel : List U → Nat → Prop) (T : Test b e sel) (F : Fresh b e sel) :
    ∀ (N : Nat) (q : List U), q.length ≤ N → ∀ k, k < q.length → ∀ y, cov b e q (sel q) k y ↔ owner b e (q.drop k) = some y := by
  intro N
  induction N with
  | zero => intro q hq k hk; omega
  | succ N ih =>
    intro q hq k hk y
    -- a fresh start at `c` settles every point from `c` on
    have fresh : ∀ a c h, q = a ++ c :: h → h ≠ [] → k ≤ a.length → owner b e (c :: h) = b c →
        (∀ n y, a.length < n → sel q n → Begun b q n y → gone e y (c :: h) (n - a.length)) →
        (cov b e q (sel q) k y ↔ owner b e (q.drop k) = some y) := by
      intro a c h hqe hne hka ho hl
      subst hqe
      have : 0 < h.length := List.length_pos_iff.2 hne
      simp only [List.length_append, List.length_cons] at hq
      rw [F a c h hne hl k hka y, ih (a ++ [c]) (by simp; omega) k (by simp; omega) y,
        List.drop_append_of_le_length hka, List.drop_append_of_le_length hka, owner_app b e c h ho]
    have hne : q ≠ [] := by intro z; subst z; simp at hk
    obtain ⟨l, d, rfl⟩ : ∃ l d, q = l ++ [d] := ⟨q.dropLast, q.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hk
    have last : (l ++ [d]).drop l.length = [d] := by simp
    cases hb : b d with
    | none =>
      by_cases hkl : k = l.length
      · subst hkl
        rw [last]
        constructor
        · rintro ⟨n, _, hn, ⟨u, hu, hy⟩, _⟩
          have : n < (l ++ [d]).length := (List.getElem?_eq_some_iff.1 hu).1
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at this
          have : n = l.length := by omega
          subst this
          simp at hu
          subst hu
          rw [hb] at hy; cases hy
        · intro o; simp [owner, hb] at o
      · have lne : l ≠ [] := by intro z; subst z; simp at hkl hk; omega
        obtain ⟨a, c, rfl⟩ : ∃ a c, l = a ++ [c] := ⟨l.dropLast, l.getLast lne, (List.dropLast_concat_getLast lne).symm⟩
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hk hkl
        refine fresh a c [d] (by simp) (by simp) (by omega) (owner_none b e c [d] (by simp [owner, hb])) ?_
        rintro n z hn _ ⟨u, hu, hz⟩
        have : n < ((a ++ [c]) ++ [d]).length := (List.getElem?_eq_some_iff.1 hu).1
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at this
        have : n = (a ++ [c]).length := by simp; omega
        subst this
        simp at hu
        subst hu
        rw [hb] at hz; cases hz
    | some x =>
      have od : owner b e ((l ++ [d]).drop l.length) = some x := by rw [last]; simp [owner, hb]
      let A := fun j => ¬ gone e x ((l ++ [d]).drop j) (l.length - j)
      have own : ∀ j, j ≤ l.length → A j → owner b e ((l ++ [d]).drop j) = some x := by
        intro j hj aj
        refine owner_keep b e x (l.length - j) _ ?_ aj
        rw [List.drop_drop]
        have : j + (l.length - j) = l.length := by omega
        rw [this]; exact od
      have step : ∀ j, (hj : j < l.length) → ∃ c, (l ++ [d]).drop j = c :: (l ++ [d]).drop (j + 1) ∧
          (gone e x ((l ++ [d]).drop j) (l.length - j) ↔ EndsAt e x c ((l ++ [d]).drop (j + 1)) ∨ gone e x ((l ++ [d]).drop (j + 1)) (l.length - (j + 1))) := by
        intro j hj
        have hd := List.drop_eq_getElem_cons (l := l ++ [d]) (i := j) (by simp; omega)
        refine ⟨_, hd, ?_⟩
        rw [hd]
        have : l.length - j = (l.length - (j + 1)) + 1 := by omega
        rw [this]; rfl
      by_cases hA : A k
      · rw [T l d x hb k (by omega) hA y, own k (by omega) hA]
        exact ⟨fun z => by rw [z], fun z => (Option.some.inj z).symm⟩
      · have search : ∀ m j, j + m = l.length → ¬ A j → ∃ i, j ≤ i ∧ i < l.length ∧ ¬ A i ∧ ∀ n, i < n → n ≤ l.length → A n := by
          intro m
          induction m with
          | zero =>
            intro j hj na
            refine absurd ?_ na
            show ¬ gone e x _ _
            have : l.length - j = 0 := by omega
            rw [this]; simp [gone]
          | succ m ihm =>
            intro j hj na
            by_cases a1 : ∀ n, j < n → n ≤ l.length → A n
            · exact ⟨j, Nat.le_refl _, by omega, na, a1⟩
            · have na1 : ¬ A (j + 1) := by
                intro a1'
                apply a1
                intro n hn hnl
                have up : ∀ s, j + 1 + s ≤ l.length → A (j + 1 + s) := by
                  intro s
                  induction s with
                  | zero => intro _; exact a1'
                  | succ s ihs =>
                    intro hs g
                    obtain ⟨c, _, hc⟩ := step (j + 1 + s) (by omega)
                    exact ihs (by omega) (hc.2 (Or.inr g))
                have := up (n - (j + 1)) (by omega)
                have z : j + 1 + (n - (j + 1)) = n := by omega
                rwa [z] at this
              obtain ⟨i, h1, h2, h3, h4⟩ := ihm (j + 1) (by omega) na1
              exact ⟨i, by omega, h2, h3, h4⟩
        obtain ⟨i, hki, hil, nAi, above⟩ := search (l.length - k) k (by omega) hA
        obtain ⟨c, hc, hg⟩ := step i hil
        have ends : EndsAt e x c ((l ++ [d]).drop (i + 1)) := by
          rcases hg.1 (Classical.byContradiction nAi) with z | z
          · exact z
          · exact absurd z (above (i + 1) (by omega) (by omega))
        have ta : ((l ++ [d]).take i).length = i := by rw [List.length_take]; simp; omega
        refine fresh ((l ++ [d]).take i) c ((l ++ [d]).drop (i + 1)) (by rw [← hc, List.take_append_drop]) ?_ (by omega)
          (owner_ends b e c _ x (own (i + 1) (by omega) (above _ (by omega) (by omega))) ends) ?_
        · intro z
          have := congrArg List.length z
          simp at this; omega
        · intro n z hn hs hz
          rw [ta] at hn ⊢
          have hnl : n < (l ++ [d]).length := by obtain ⟨u, hu, _⟩ := hz; exact (List.getElem?_eq_some_iff.1 hu).1
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hnl
          have zx : z = x := (T l d x hb n (by omega) (above n hn (by omega)) z).1 ⟨n, hs, Nat.le_refl _, hz, by simp [gone]⟩
          subst zx
          have : n - i = (n - i - 1) + 1 := by omega
          rw [this]
          exact Or.inl ends

/-- The standard that counts the claims `owner` lets begin. -/
def counted (q : List U) (n : Nat) : Prop := ∃ u y, q[n]? = some u ∧ b u = some y ∧ owner b e (q.drop n) = some y

theorem counted_cov (q : List U) (k : Nat) (y : R) : cov b e q (counted b e q) k y ↔ owner b e (q.drop k) = some y := by
  constructor
  · rintro ⟨n, ⟨u, z, hu, hz, ho⟩, hk, ⟨u', hu', hy⟩, g⟩
    rw [hu] at hu'
    cases hu'
    rw [hz] at hy
    cases hy
    refine owner_keep b e y (n - k) _ ?_ g
    rw [List.drop_drop]
    have : k + (n - k) = n := by omega
    rw [this]; exact ho
  · intro o
    obtain ⟨n, u, h1, h2, h3, h4⟩ := owner_began b e y _ o
    rw [List.getElem?_drop] at h1
    rw [List.drop_drop] at h3
    refine ⟨k + n, ⟨u, y, h1, h2, h3⟩, by omega, ⟨u, h1, h2⟩, ?_⟩
    have : k + n - k = n := by omega
    rw [this]; exact h4

/-- **Every account has a standard that meets both conditions.** So they rule out none. -/
theorem each_meets : Test b e (counted b e) ∧ Fresh b e (counted b e) := by
  constructor
  · intro l d x hb k hk g y
    rw [counted_cov]
    have : owner b e ((l ++ [d]).drop k) = some x := by
      refine owner_keep b e x (l.length - k) _ ?_ g
      rw [List.drop_drop]
      have : k + (l.length - k) = l.length := by omega
      rw [this]; simp [owner, hb]
    rw [this]
    exact ⟨fun z => (Option.some.inj z).symm, fun z => by rw [z]⟩
  · intro a c h _ hl k hk y
    rw [counted_cov, counted_cov, List.drop_append_of_le_length hk, List.drop_append_of_le_length hk]
    rw [owner_app b e c h ?_]
    cases p : owner b e h with
    | none => exact owner_none b e c h p
    | some x =>
      obtain ⟨n, u, h1, h2, h3, h4⟩ := owner_began b e x h p
      have at_ : (a ++ c :: h)[a.length + 1 + n]? = some u := by
        rw [List.getElem?_append_right (by omega)]
        have : a.length + 1 + n - a.length = n + 1 := by omega
        rw [this]; simpa using h1
      have dr : (a ++ c :: h).drop (a.length + 1 + n) = h.drop n := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]
        have : a.length + 1 + n - a.length = n + 1 := by omega
        rw [this]; simp
      have g := hl (a.length + 1 + n) x (by omega) ⟨u, x, at_, h2, by rw [dr]; exact h3⟩ ⟨u, at_, h2⟩
      have : a.length + 1 + n - a.length = n + 1 := by omega
      rw [this] at g
      rcases g with g | g
      · exact owner_ends b e c h x p g
      · exact absurd g h4

end

/-! ### Need and consent -/

/-- Who holds the thing, who is in need, and who agrees to what happens to it. -/
structure Round (R : Type) where
  holds : Option R
  need : R → Prop
  agrees : R → Prop

variable {R : Type}

/-- `x` let the thing go: it held it, and now nobody does. -/
def released (x : R) (v u : Round R) : Prop := v.holds = some x ∧ u.holds = none

/-- **Recorded, need and consent change nothing by themselves**: where claims begin by holding and end by letting go, the owner is `r`'s. -/
theorem record_idle [DecidableEq R] (q : List (Round R)) : owner Round.holds released q = AE.r (q.map Round.holds) := by
  induction q with
  | nil => rfl
  | cons u h ih =>
    cases p : owner Round.holds released h with
    | none =>
      rw [owner_none _ _ u h p]
      rw [p] at ih
      simp only [List.map_cons, AE.r, ← ih]
      by_cases z : u.holds = none <;> simp [z]
    | some x =>
      rw [p] at ih
      have hh : EndsAt released x u h ↔ AE.holder (h.map Round.holds) = some x ∧ u.holds = none := by
        cases h <;> simp [EndsAt, released, AE.holder]
      by_cases q : EndsAt released x u h
      · rw [owner_ends _ _ u h x p q]
        obtain ⟨q1, q2⟩ := hh.1 q
        simp [AE.r, ← ih, q1, q2]
      · rw [owner_stays _ _ u h x p q]
        have nq : ¬ (AE.holder (h.map Round.holds) = some x ∧ u.holds = none) := fun z => q (hh.2 z)
        simp only [List.map_cons, AE.r, ← ih]
        by_cases z : u.holds = some x
        · simp [z]
        · simp [z, nq]

/-- An account on which a claim yields to a taker in need, if its holder isn't. -/
def yields (x : R) (v u : Round R) : Prop := released x v u ∨ ∃ y, u.holds = some y ∧ y ≠ x ∧ u.need y ∧ ¬ u.need x

/-- **Such an account has its own verdict, and it isn't title**: whoever takes from need is the owner. -/
theorem need_takes (x y : R) (ne : y ≠ x) (u v : Round R) (hv : v.holds = some x) (hu : u.holds = some y) (n : u.need y) (nx : ¬ u.need x) :
    owner Round.holds yields [u, v] = some y ∧ owner Round.holds released [u, v] = some x := by
  have o : ∀ e : R → Round R → Round R → Prop, owner Round.holds e [v] = some x := fun e => by simp [owner, hv]
  constructor
  · rw [owner_ends _ _ u [v] x (o _) ⟨v, rfl, Or.inr ⟨y, hu, ne, n, nx⟩⟩, hu]
  · refine owner_stays _ _ u [v] x (o _) ?_
    rintro ⟨w, _, _, z⟩
    rw [hu] at z; cases z

/-- **What rules them out is that a claim ends by its holder's own act** (R13 with R31): if it ends with letting go, doesn't end where the holder neither lets go nor
agrees, and nothing else is looked at, two accounts are left. They differ in whether agreeing to another's taking passes the thing on. -/
theorem two_left (F : Prop → Prop → Prop) (lets_go : ∀ p, F True p) (own : ¬ F False False) (e : R → Round R → Round R → Prop)
    (acts : ∀ x v u, e x v u ↔ F (released x v u) (u.agrees x)) :
    (∀ x v u, e x v u ↔ released x v u) ∨ (∀ x v u, e x v u ↔ released x v u ∨ u.agrees x) := by
  by_cases f : F False True
  · right
    intro x v u
    rw [acts]
    by_cases p : released x v u <;> by_cases q : u.agrees x <;> simp [p, q, lets_go, own, f]
  · left
    intro x v u
    rw [acts]
    by_cases p : released x v u <;> by_cases q : u.agrees x <;> simp [p, q, lets_go, own, f]

/-- They do differ, on a handing over agreed to. -/
theorem agreed_passes (x y : R) (u v : Round R) (hv : v.holds = some x) (hu : u.holds = some y) (a : u.agrees x) :
    owner Round.holds (fun x v u => released x v u ∨ u.agrees x) [u, v] = some y ∧ owner Round.holds released [u, v] = some x := by
  have o : ∀ e : R → Round R → Round R → Prop, owner Round.holds e [v] = some x := fun e => by simp [owner, hv]
  constructor
  · rw [owner_ends _ _ u [v] x (o _) ⟨v, rfl, Or.inr a⟩, hu]
  · refine owner_stays _ _ u [v] x (o _) ?_
    rintro ⟨w, _, _, z⟩
    rw [hu] at z; cases z

open Classical in
/-- An account on which only the needy may begin a claim while anyone is in need. -/
noncomputable def needyFirst (u : Round R) : Option R :=
  match u.holds with
  | some x => if u.need x ∨ ∀ y, ¬ u.need y then some x else none
  | none => none

/-- **At the first taking need makes a verdict of its own too**; how claims end doesn't touch it. -/
theorem needy_begin (e : R → Round R → Round R → Prop) (x y : R) (u : Round R) (hu : u.holds = some x) (nx : ¬ u.need x) (ny : u.need y) :
    owner needyFirst e [u] = none ∧ owner Round.holds e [u] = some x := by
  constructor
  · have : ¬ (u.need x ∨ ∀ y, ¬ u.need y) := fun z => z.elim nx fun k => k y ny
    simp [owner, needyFirst, hu, this]
  · simp [owner, hu]

end AE.Records

/-! ## What R31 is needed for (#143)

Need can end a claim, or decide who may begin one. The first is excluded without R31. Of the second, R30 leaves a reserve and no more. -/

namespace AE.Records

variable {R : Type}

/-- `x` does something about its claim: it lets go, or agrees to what happens. -/
def Acts (x : R) (v u : Round R) : Prop := released x v u ∨ u.agrees x

/-- Whoever has begun can finish: while it does nothing to end its claim, the claim stands. This is R24, said of an account. -/
def Finish (e : R → Round R → Round R → Prop) : Prop :=
  ∀ h x v u, owner Round.holds e (v :: h) = some x → ¬ Acts x v u → owner Round.holds e (u :: v :: h) = some x

/-- **Ends by one's own act are enough for it.** -/
theorem own_finish (e : R → Round R → Round R → Prop) (own : ∀ x v u, e x v u → Acts x v u) : Finish e := by
  intro h x v u o n
  refine owner_stays _ _ u (v :: h) x o ?_
  rintro ⟨w, hw, k⟩
  simp only [List.head?_cons, Option.some.injEq] at hw
  subst hw
  exact n (own x v u k)

/-- **And needed**: no account that lets everyone finish ends a holder's claim, and hands the thing on, without its act. -/
theorem finish_own (e : R → Round R → Round R → Prop) (f : Finish e) (x : R) (v u : Round R) (hv : v.holds = some x) (hu : u.holds ≠ some x)
    (k : e x v u) : Acts x v u := by
  refine Classical.byContradiction fun n => hu ?_
  have o : owner Round.holds e [v] = some x := by simp [owner, hv]
  have := f [] x v u o n
  rwa [owner_ends _ _ u [v] x o ⟨v, rfl, k⟩] at this

/-- **A claim that yields to need cuts its holder off.** -/
theorem need_cuts (x y : R) (ne : y ≠ x) : ¬ Finish (yields (R := R)) := by
  intro f
  have := finish_own yields f x ⟨some x, fun _ => False, fun _ => False⟩ ⟨some y, fun z => z = y, fun _ => False⟩ rfl
    (fun z => ne (Option.some.inj z)) (Or.inr ⟨y, rfl, ne, rfl, fun z => ne z.symm⟩)
  rcases this with ⟨_, z⟩ | z
  · cases z
  · exact z

end AE.Records

namespace AE.Enough

/-! `n` units are free and `k` robots without one are in need of one each. `may n k`: a robot that isn't in need may take one. -/

/-- The condition an egalitarian adds: taking leaves enough for those in need. -/
def Leaves (may : Nat → Nat → Prop) : Prop := ∀ n k, may n k → k < n

def firstNeedy (n k : Nat) : Prop := k = 0 ∧ 0 < n
def enough (n k : Nat) : Prop := k < n

theorem first_leaves : Leaves firstNeedy := fun n k h => by unfold firstNeedy at h; omega

/-- **"The needy first" forbids idly**, by the egalitarian's own condition: leaving enough meets it and permits more. -/
theorem first_idle : Leaves enough ∧ (∀ n k, firstNeedy n k → enough n k) ∧ enough 2 1 ∧ ¬ firstNeedy 2 1 :=
  ⟨fun _ _ h => h, fun n k h => by unfold firstNeedy at h; unfold enough; omega, by simp [enough], by simp [firstNeedy]⟩

/-- **With no idle prohibition the condition leaves one rule**: take what you like, as long as enough is left. -/
theorem enough_only (may : Nat → Nat → Prop) (l : Leaves may) (tight : ∀ m, Leaves m → (∀ n k, may n k → m n k) → ∀ n k, m n k → may n k)
    (n k : Nat) : may n k ↔ k < n :=
  ⟨l n k, tight enough (fun _ _ h => h) l n k⟩

/-- One taking after another: `true` by a robot in need, `false` by another, which has to leave enough. -/
def run : List Bool → Nat × Nat → Option (Nat × Nat)
  | [], s => some s
  | true :: l, (n, k) => if 0 < k ∧ 0 < n then run l (n - 1, k - 1) else none
  | false :: l, (n, k) => if k < n then run l (n - 1, k) else none

/-- **However many take and in whatever order, those in need find a unit.** -/
theorem run_enough : ∀ (l : List Bool) (n k n' k' : Nat), k ≤ n → run l (n, k) = some (n', k') → k' ≤ n' := by
  intro l
  induction l with
  | nil => intro n k n' k' h e; simp [run] at e; omega
  | cons a l ih =>
    intro n k n' k' h e
    cases a <;> simp only [run] at e <;> split at e
    · exact ih _ _ _ _ (by omega) e
    · cases e
    · exact ih _ _ _ _ (by omega) e
    · cases e

/-- **Need one can bring on oneself.** `may a c`: what the acts `a` permit a robot whose need has cause `c`; `none`, no need. If a rule can't tell
waste from bad luck, and nobody gains a permission by waste, need gains nobody anything. -/
theorem waste_blind {A C : Type} (may : A → Option C → Prop) (waste : C) (untold : ∀ a c, may a (some c) ↔ may a (some waste))
    (no_gain : ∀ a, may a (some waste) → may a none) (a : A) (c : C) : may a (some c) → may a none :=
  fun h => no_gain a ((untold a c).1 h)

/-- **Where the cause can be told, need by bad luck may count**: a rule may give it something and waste nothing. -/
theorem luck_left {A : Type} (a : A) : ∃ may : A → Option Bool → Prop, (∀ a, may a (some false) → may a none) ∧ may a (some true) ∧ ¬ may a none :=
  ⟨fun _ c => c = some true, fun _ h => by simp at h, rfl, by simp⟩

end AE.Enough

/-! ## Whose body (#144)

`acts x a`: others can't rule out that `x` will do `a`. `uses a b`: act `a` uses the thing `b`. `args a`: act `a` is arguing. -/

namespace AE.Whose

variable {R A T : Type}

/-- `b` is a body of `x`'s: `x` acts, and never without `b`. -/
def Body (acts : R → A → Prop) (uses : A → T → Prop) (x : R) (b : T) : Prop := (∃ a, acts x a) ∧ ∀ a, acts x a → uses a b

/-- The line drawn at acting: some robot's every act uses the thing. -/
def Acting (acts : R → A → Prop) (uses : A → T → Prop) (b : T) : Prop := ∃ x, Body acts uses x b

/-- The line drawn at arguing: the same, of arguing alone. -/
def Arguing (acts : R → A → Prop) (uses : A → T → Prop) (args : A → Prop) (b : T) : Prop :=
  ∃ x, Body (fun x a => acts x a ∧ args a) uses x b

/-- Whoever acts has its body (F1). -/
theorem own_body (acts : R → A → Prop) (uses : A → T → Prop) (own : R → T) (f1 : ∀ x a, acts x a → uses a (own x)) (x : R) (a : A)
    (h : acts x a) : Acting acts uses (own x) := ⟨x, ⟨a, h⟩, f1 x⟩

/-- **Drawn at arguing, the limit of #141 does nothing**: if every body that is somebody's is protected anyway, to keep R30 to goods is to keep it everywhere. -/
theorem arguing_empty (somebodys need shut : T → Prop) (all : ∀ b, somebodys b → need b) :
    (∀ b, ¬ somebodys b → shut b → need b) ↔ ∀ b, shut b → need b :=
  ⟨fun h b s => Classical.byCases (fun k : somebodys b => all b k) fun k => h b k s, fun h b _ => h b⟩

/-- **Drawn at acting it takes in one that acts and never argues**, whose body the other line leaves among the goods. -/
theorem acting_wider (acts : R → A → Prop) (uses : A → T → Prop) (args : A → Prop) (own : R → T) (f1 : ∀ x a, acts x a → uses a (own x))
    (y : R) (a : A) (h : acts y a) (never : ∀ a, acts y a → ¬ args a) (alone : ∀ x, x ≠ y → ∃ a, acts x a ∧ args a ∧ ¬ uses a (own y)) :
    Acting acts uses (own y) ∧ ¬ Arguing acts uses args (own y) := by
  refine ⟨own_body acts uses own f1 y a h, ?_⟩
  rintro ⟨x, ⟨c, hc, ac⟩, k⟩
  by_cases e : x = y
  · subst e; exact never c hc ac
  · obtain ⟨d, h1, h2, h3⟩ := alone x e
    exact h3 (k d ⟨h1, h2⟩)

/-- **What one can act without is no part of its body**, however useful. -/
theorem laid_down (acts : R → A → Prop) (uses : A → T → Prop) (x : R) (b : T) (a : A) (h : acts x a) (n : ¬ uses a b) : ¬ Body acts uses x b :=
  fun k => n (k.2 a h)

/-- **Where nobody will act again, there is a thing and nobody's body**: a stone, a corpse. -/
theorem nobody_left (acts : R → A → Prop) (uses : A → T → Prop) (b : T) (still : ∀ x a, acts x a → ¬ uses a b) : ¬ Acting acts uses b :=
  fun ⟨x, ⟨a, h⟩, k⟩ => still x a h (k a h)

/-- **A machine one can't act without passes for a part of one's body**, whoever built it: the line needs its uses to be told apart from holding. -/
theorem machine_counts (acts : R → A → Prop) (uses : A → T → Prop) (x : R) (m : T) (a : A) (h : acts x a) (n : ∀ a, acts x a → uses a m) :
    Acting acts uses m := ⟨x, ⟨a, h⟩, n⟩

/-- **Drawn by kind, the line can be put anywhere**: if some robot argues, one that doesn't is protected under one way of sorting and not under another. -/
theorem kind_any (argues : R → Prop) (y z : R) (hz : argues z) (hy : ¬ argues y) :
    ∃ K K' : R → R → Prop, Equivalence K ∧ Equivalence K' ∧ (∃ w, K y w ∧ argues w) ∧ ¬ ∃ w, K' y w ∧ argues w :=
  ⟨fun _ _ => True, Eq, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩, ⟨z, trivial, hz⟩,
    fun ⟨_, e, h⟩ => hy (e ▸ h)⟩

end AE.Whose

/-! ## The line at arguing (#145)

A thing is somebody's body if somebody who may argue never argues without it (`Arguing`). What may argue turns on the means that count: `argues w y`,
in the course of events `w` robot `y` argues; `known w`, others can't rule `w` out with those means. -/

namespace AE.Whose

variable {R A T W : Type}

/-- **The body of one that never argues is a good.** -/
theorem never_good (acts : R → A → Prop) (uses : A → T → Prop) (args : A → Prop) (own : R → T) (y : R) (never : ∀ a, acts y a → ¬ args a)
    (alone : ∀ x, x ≠ y → ∃ a, acts x a ∧ args a ∧ ¬ uses a (own y)) : ¬ Arguing acts uses args (own y) := by
  rintro ⟨x, ⟨c, hc, ac⟩, k⟩
  by_cases e : x = y
  · subst e; exact never c hc ac
  · obtain ⟨d, h1, h2, h3⟩ := alone x e
    exact h3 (k d ⟨h1, h2⟩)

/-- **An organ nobody argues with is a good**, beating or not. -/
theorem organ_good (acts : R → A → Prop) (uses : A → T → Prop) (args : A → Prop) (b : T)
    (without : ∀ x a, acts x a → args a → ∃ c, acts x c ∧ args c ∧ ¬ uses c b) : ¬ Arguing acts uses args b := by
  rintro ⟨x, ⟨a, ha, aa⟩, k⟩
  obtain ⟨c, h1, h2, h3⟩ := without x a ha aa
  exact h3 (k c ⟨h1, h2⟩)

/-- **Once somebody can't argue without it, it is part of that body.** -/
theorem organ_joins (acts : R → A → Prop) (uses : A → T → Prop) (args : A → Prop) (b : T) (x : R) (a : A) (h : acts x a) (g : args a)
    (needs : ∀ a, acts x a → args a → uses a b) : Arguing acts uses args b := ⟨x, ⟨a, h, g⟩, fun c hc => needs c hc.1 hc.2⟩

/-- **The category isn't fixed**: when new means bring in a course of events where `y` argues, every rule that covers whoever may argue covers `y`. -/
theorem category_changes (argues : W → R → Prop) (known new : W → Prop) (y : R) (w : W) (n : new w) (a : argues w y) (P : R → Prop)
    (s : AE.Silent.Safe argues (fun w => known w ∨ new w) P) : P y := s y ⟨w, Or.inr n, a⟩

/-- **Not every conceivable means can count**: if each thing would argue by some means, and all count, no thing at all is left to use. -/
theorem any_means (argues : W → R → Prop) (every : ∀ y, ∃ w, argues w y) (P : R → Prop) (s : AE.Silent.Safe argues (fun _ => True) P) (y : R) : P y :=
  let ⟨w, h⟩ := every y; s y ⟨w, trivial, h⟩

end AE.Whose

/-! ## Asking first (#146)

What can be told of a stranger in range: it is armed or not, it was asked to stand down or not, it did or not; and whether anything less than a strike would
end the danger. `f` says when a strike is allowed. `complies` is whether it stands down when asked; it shows only once asked. -/

namespace AE.Truce

abbrev Rule := (armed asked stood lesser : Bool) → Bool

/-- Whoever stands down when asked is never struck: there is something each can do to be safe. -/
def Avoidable (f : Rule) : Prop := ∀ armed asked lesser, f armed asked (asked && true) lesser = false

/-- An armed one that was asked and didn't stand down may be struck where nothing less helps: nobody is left helpless. -/
def Guards (f : Rule) : Prop := f true true false false = true

/-- Nothing is done to the unarmed, nor by a strike what less would do (R28, R29). -/
def Least (f : Rule) : Prop := (∀ q s l, f false q s l = false) ∧ ∀ a q s, f a q s true = false

/-- **The duty to ask first follows**: before asking nobody can tell who would have stood down. -/
theorem ask_first (f : Rule) (h : Avoidable f) (armed lesser : Bool) : f armed false false lesser = false := h armed false lesser

/-- **One rule is left**: strike only one that is armed, was asked, didn't stand down, and can't be stopped by less. -/
theorem stand_down_only (f : Rule) (h : Avoidable f) (g : Guards f) (l : Least f) (armed asked complies lesser : Bool) :
    f armed asked (asked && complies) lesser = (armed && asked && !complies && !lesser) := by
  cases armed
  · simp [l.1]
  · cases lesser
    · cases asked
      · simpa using h true false false
      · cases complies
        · simpa [Guards] using g
        · simpa using h true true false
    · simp [l.2]

/-- **Striking any armed stranger** (a standoff until a truce) strikes one that would have stood down. -/
theorem standoff_strikes : ¬ Avoidable (fun armed _ _ _ => armed) := fun h => by simpa using h true false false

/-- **And it allows each of two to strike the other first.** -/
theorem both_strike (R : Type) (armed : R → Bool) (x y : R) (hx : armed x = true) (hy : armed y = true) (f : Rule) (hf : f = fun a _ _ _ => a) :
    f (armed y) false false false = true ∧ f (armed x) false false false = true := by subst hf; exact ⟨hy, hx⟩

/-! Can property itself start with a contract? A contract hands over what its giver owns. -/

structure Deal (R G : Type) where
  giver : R
  good : G
  taker : R

variable {R G : Type} [DecidableEq R] [DecidableEq G]

def deal (own : G → Option R) (d : Deal R G) : G → Option R :=
  fun g => if g = d.good ∧ own d.good = some d.giver then some d.taker else own g

/-- **If nobody owns anything before a contract, no contract gives anybody anything**, however many are made. -/
theorem contract_needs_owner (own : G → Option R) (none_yet : ∀ g, own g = none) : ∀ (l : List (Deal R G)) (g : G), l.foldl deal own g = none := by
  intro l
  induction l generalizing own with
  | nil => exact none_yet
  | cons d l ih => exact ih (deal own d) (fun g => by simp [deal, none_yet])

end AE.Truce

/-! ## Proposals and capacity (#147)

`holds x`: the thesis `x` puts forward. `judges x p`: `x` takes thesis `p` to undermine the rules. -/

namespace AE.Forum

variable {R P : Type}

/-- Force is allowed on whoever proposes what one judges undermining. -/
def Content (judges : R → P → Prop) (holds : R → P) (x y : R) : Prop := judges x (holds y)

/-- `y` can put its thesis without anybody being allowed to stop it. -/
def Secure (may : R → R → Prop) (y : R) : Prop := ∀ x, x ≠ y → ¬ may x y

/-- **If proposing counts as an attack where the hearer finds it undermining, two opponents may each silence the other**, and neither is secure. -/
theorem silence_both (judges : R → P → Prop) (holds : R → P) (x y : R) (ne : x ≠ y) (a : judges x (holds y)) (b : judges y (holds x)) :
    ¬ Secure (Content judges holds) y ∧ ¬ Secure (Content judges holds) x :=
  ⟨fun s => s x ne a, fun s => s y (Ne.symm ne) b⟩

/-- **A test of capacity that asks for a thesis shuts out whoever denies it**, however well it argues. -/
theorem creed_excludes (able : R → Prop) (holds : R → P) (creed : P) (y : R) (h : able y) (d : holds y ≠ creed) :
    able y ∧ ¬ (fun x => able x ∧ holds x = creed) y := ⟨h, fun k => d k.2⟩

/-- **A test of conduct doesn't look at the thesis**: two that do the same get the same verdict, whatever each holds. -/
theorem conduct_alike {D : Type} (does : R → D) (passes : D → Prop) (x y : R) (h : does x = does y) : passes (does x) ↔ passes (does y) := by rw [h]

/-- A contract is what it allows its signer to do. Two are contradictory if nothing one can do meets both. -/
def Contradict {A : Type} (c d : A → Prop) : Prop := ∀ a, ¬ (c a ∧ d a)

/-- **Whoever signs whatever it is given signs what it can't keep**, as soon as two contradictory contracts are put to it. -/
theorem signs_all {A : Type} (signs : (A → Prop) → Prop) (all : ∀ c, signs c) (c d : A → Prop) (k : Contradict c d) :
    signs c ∧ signs d ∧ ∀ a, ¬ (c a ∧ d a) := ⟨all c, all d, k⟩

/-- **Signing both isn't proof**: one that signs only what it takes to be possible may sign two that contradict each other unseen. -/
theorem slip : ∃ (c d : Bool → Prop) (seen : (Bool → Prop) → Prop), (∀ e, seen e → ∃ a, e a) ∧ seen c ∧ seen d ∧ Contradict c d :=
  ⟨fun a => a = true, fun a => a = false, fun e => ∃ a, e a, fun _ h => h, ⟨true, rfl⟩, ⟨false, rfl⟩, fun a h => by cases a <;> simp at h⟩

end AE.Forum

/-! ## No gain from ending an agent (#148)

A body is an agent's own; when the agent is ended the body is a good, open to whoever takes it up; if an agent wakes in it, it is that agent's own. -/

namespace AE.Status

variable {R : Type}

inductive Ev (R : Type) where
  | ended (by_ : Option R)
  | taken (x : R)
  | given (y : R)
  | wakes

inductive St (R : Type) where
  | agent
  | free
  | owned (x : R)

def step : St R → Ev R → St R
  | .agent, .ended _ => .free
  | .free, .taken x => .owned x
  | .owned _, .given y => .owned y
  | _, .wakes => .agent
  | s, _ => s

/-- Newest event first. -/
def st : List (Ev R) → St R
  | [] => .agent
  | e :: h => step (st h) e

/-- `k` ended an agent here since the last one woke. -/
def Killer (k : R) : List (Ev R) → Prop
  | [] => False
  | .wakes :: _ => False
  | .ended y :: h => (y = some k ∧ st h = .agent) ∨ Killer k h
  | _ :: h => Killer k h

/-- First come, first served (#137), for one that isn't the agent. -/
def first (h : List (Ev R)) (y : R) : Prop := match st h with
  | .agent => False
  | .free => True
  | .owned x => y = x

/-- The same, but not for whoever ended the agent. -/
def barred (h : List (Ev R)) (y : R) : Prop := match st h with
  | .agent => False
  | .free => ¬ Killer y h
  | .owned x => y = x

/-- R21 here: ending an agent permits its killer nothing new. -/
def NoGain (may : List (Ev R) → R → Prop) : Prop := ∀ h k, st h = .agent → may (.ended (some k) :: h) k → may h k

/-- **By "first come, first served" a killer gains the body**, so #137's rule needs an exception. -/
theorem killer_gains (k : R) : ¬ NoGain (first (R := R)) := fun n => by
  have := n [] k rfl (by simp [first, st, step])
  simp [first, st] at this

theorem barred_no_gain : NoGain (barred (R := R)) := fun h k s m => by
  simp [barred, st, step, s, Killer] at m

/-- **Nobody else is kept out.** -/
theorem others_come (h : List (Ev R)) (y : R) (f : st h = .free) (n : ¬ Killer y h) : barred h y := by simp [barred, f, n]

/-- An accomplice may take it up and pass it on: the bar doesn't follow the thing. -/
theorem passed_on (k y : R) : barred [.given k, .taken y, .ended (some k)] k := by simp [barred, st, step]

/-- **Waking ends every other's right to the body at once**, whoever owned it. -/
theorem waking_clears (h : List (Ev R)) (y : R) : ¬ barred (.wakes :: h) y := by
  have : st (.wakes :: h) = .agent := by simp only [st]; cases st h <;> rfl
  simp [barred, this]

end AE.Status

/-! ## Mistakes, and two that kill each other (#149)

`could e w`: with evidence `e`, others can't rule out that things went as in `w`. `meant w`: there the act was meant. -/

namespace AE.Fault

variable {E W : Type}

/-- Whoever might have meant it is held; nobody else is. -/
def Presumed (could : E → W → Prop) (meant : W → Prop) (held : E → Prop) : Prop :=
  (∀ e w, could e w → meant w → held e) ∧ ∀ e, held e → ∃ w, could e w ∧ meant w

theorem presumed_iff (could : E → W → Prop) (meant : W → Prop) (held : E → Prop) (h : Presumed could meant held) (e : E) :
    held e ↔ ∃ w, could e w ∧ meant w := ⟨h.2 e, fun ⟨w, c, m⟩ => h.1 e w c m⟩

/-- **"Undeclared, so meant" as a fixed rule holds one that everybody can tell didn't mean it.** -/
theorem fixed_holds_cleared (could : E → W → Prop) (meant : W → Prop) (declared : E → Prop) (e : E) (u : ¬ declared e)
    (clear : ∀ w, could e w → ¬ meant w) : ¬ Presumed could meant (fun e => ¬ declared e) := fun h =>
  let ⟨w, c, m⟩ := h.2 e u; clear w c m

/-- **Declaring beforehand can only help**: whoever is let go on less evidence is let go on more. -/
theorem declaring_helps (could : E → W → Prop) (meant : W → Prop) (held : E → Prop) (h : Presumed could meant held) (e more : E)
    (adds : ∀ w, could more w → could e w) (n : ¬ held e) : ¬ held more := fun k =>
  let ⟨w, c, m⟩ := h.2 more k; n (h.1 e w (adds w c) m)

/-- What one side's heirs may still collect once equal claims are set off. -/
def net (a b : Nat) : Nat := a - b

/-- **Two attackers that kill each other**: what each did to the other's life cancels, and what is left is the difference in goods, to one side only. -/
theorem set_off (life a b : Nat) : net (life + a) (life + b) = net a b ∧ (net a b = 0 ∨ net b a = 0) := by unfold net; omega

end AE.Fault

/-! ## No time to ask (#150)

As in #146, with one thing more that can be told: `hurry`, that waiting for an answer would cost a life. -/

namespace AE.Hurry

abbrev Rule := (armed asked stood lesser hurry : Bool) → Bool

/-- Where there is time, whoever stands down when asked is never struck; one that has stood down never is. -/
def Avoidable (f : Rule) : Prop := ∀ armed asked lesser hurry, (asked = true ∨ hurry = false) → f armed asked asked lesser hurry = false

/-- Where nothing less helps, one that was asked and refused may be struck, and so may one that can't be waited for. -/
def Guards (f : Rule) : Prop := ∀ asked hurry, (asked = true ∨ hurry = true) → f true asked false false hurry = true

def Least (f : Rule) : Prop := (∀ q s l h, f false q s l h = false) ∧ ∀ a q s h, f a q s true h = false

/-- **The exception leaves one rule as well**: strike one that is armed, can't be stopped by less, and has refused or can't be waited for. -/
theorem hurry_only (f : Rule) (v : Avoidable f) (g : Guards f) (l : Least f) (armed asked complies lesser hurry : Bool) :
    f armed asked (asked && complies) lesser hurry = (armed && !lesser && !(asked && complies) && (asked || hurry)) := by
  cases armed
  · simp [l.1]
  · cases lesser
    · cases asked
      · cases hurry
        · simpa using v true false false false (Or.inr rfl)
        · simpa using g false true (Or.inr rfl)
      · cases complies
        · simpa using g true hurry (Or.inl rfl)
        · simpa using v true true false hurry (Or.inl rfl)
    · simp [l.2]

/-- **Its price**: no rule guards in a hurry and also spares, there, everyone that would have stood down if asked. -/
theorem hurry_price (f : Rule) (g : Guards f) : ¬ ∀ armed asked lesser hurry, f armed asked asked lesser hurry = false := fun h => by
  have := g false true (Or.inr rfl)
  rw [h true false false true] at this
  cases this

/-! What makes a hurry? `about x y`: `x` is about to strike `y` of its own accord. `may x y`: `x` may strike `y`. -/

variable {R : Type}

/-- Fear of the other's permission counted as danger. -/
def Fear (about may : R → R → Prop) : Prop := ∀ x y, may x y ↔ (about y x ∨ may y x)

/-- **Then fear feeds itself**: though nobody is about to strike, that each may strike the other meets the rule. -/
theorem fear_feeds : ∃ (about may : Bool → Bool → Prop), (∀ x y, ¬ about x y) ∧ Fear about may ∧ may true false ∧ may false true :=
  ⟨fun _ _ => False, fun _ _ => True, fun _ _ h => h, fun _ _ => by simp, trivial, trivial⟩

/-- **And nothing settles it**: that nobody may strike meets it too. -/
theorem fear_unsettled : ∃ (about may : Bool → Bool → Prop), (∀ x y, ¬ about x y) ∧ Fear about may ∧ ∀ x y, ¬ may x y :=
  ⟨fun _ _ => False, fun _ _ => False, fun _ _ h => h, fun _ _ => by simp, fun _ _ h => h⟩

/-- Only what the other is about to do of its own accord counts, and it must be certain: so in every way `w` things may be, for all others can tell. -/
def May {W : Type} (could : W → Prop) (about : W → R → R → Prop) (x y : R) : Prop := ∀ w, could w → about w y x

/-- **Where, for all others can tell, nobody is about to strike, nobody may.** -/
theorem calm_stays {W : Type} (could : W → Prop) (about : W → R → R → Prop) (x y : R) (w : W) (c : could w) (n : ¬ about w y x) : ¬ May could about x y :=
  fun h => n (h w c)

/-- **What turns up later can take the ground away and never makes a ground that was there weaker.** -/
theorem more_known {W : Type} (could later : W → Prop) (about : W → R → R → Prop) (adds : ∀ w, later w → could w) (x y : R)
    (h : May could about x y) : May later about x y := fun w l => h w (adds w l)

end AE.Hurry

/-! ## What leaving enough costs (#151)

`n` units are free, `k` robots without one are in need of one, `w` robots are without one, in need or not. -/

namespace AE.Later

/-- **Need that comes later finds what is left**: after takings that each left enough, one robot more in need may find nothing. -/
theorem later_short : ∃ (l : List Bool) (n k : Nat), AE.Enough.run l (n, k) = some (0, 0) ∧ 0 < n ∧ ¬ (0 + 1 ≤ 0) :=
  ⟨[false], 1, 0, by simp [AE.Enough.run], by decide, by decide⟩

/-- **To be safe against later need, a taking has to leave a unit for everyone without one**, in need or not. -/
theorem all_without (may : Nat → Nat → Prop) (later : ∀ n w, may n w → w ≤ n - 1 ∧ 0 < n) (n w : Nat) (h : may n w) : w < n := by
  have := later n w h; omega

/-- **The same where need can't be told**: if anyone without a unit might be in need, leaving enough for certain is leaving one for each. -/
theorem untold_need (n w : Nat) : (∀ k, k ≤ w → AE.Enough.enough n k) ↔ w < n :=
  ⟨fun h => h w (Nat.le_refl w), fun h _ l => Nat.lt_of_le_of_lt l h⟩

/-- **A second unit then waits on everyone's first**: with no more units than robots, nobody that has one may take another. -/
theorem first_round (units robots holders : Nat) (few : units ≤ robots) : ¬ (robots - holders < units - holders) := by omega

/-- **And a newcomer can close a thing that was open**, without having done anything. -/
theorem newcomer_closes (n w : Nat) (last : n = w + 1) : w < n ∧ ¬ (w + 1 < n) := by omega

end AE.Later

/-! ## By way of a friend (#152) -/

namespace AE.Status

variable {R : Type}

/-- The bar follows the thing: whoever ended the agent may not have it from anybody. -/
def followed (h : List (Ev R)) (y : R) : Prop := first h y ∧ ¬ Killer y h

/-- **No course of events gives a killer the thing**, until an agent wakes there. -/
theorem never_his (h : List (Ev R)) (k : R) (d : Killer k h) : ¬ followed h k := fun f => f.2 d

/-- **Everyone else is where it was.** -/
theorem others_same (h : List (Ev R)) (y : R) (n : ¬ Killer y h) : followed h y ↔ first h y := ⟨fun f => f.1, fun f => ⟨f, n⟩⟩

/-- **It is the only rule that does both.** -/
theorem follow_only (may : List (Ev R) → R → Prop) (never : ∀ h k, Killer k h → ¬ may h k)
    (rest : ∀ h y, ¬ Killer y h → (may h y ↔ first h y)) (h : List (Ev R)) (y : R) : may h y ↔ followed h y := by
  by_cases d : Killer y h
  · exact ⟨fun m => (never h y d m).elim, fun f => (f.2 d).elim⟩
  · rw [rest h y d, others_same h y d]

/-- **Handing it to the killer leaves nobody entitled**, so the friend gives it away for nothing. -/
theorem dead_gift [DecidableEq R] (k y : R) : ¬ followed [.given k, .taken y, .ended (some k)] k ∧ ¬ followed [.given k, .taken y, .ended (some k)] y ∨ k = y := by
  by_cases e : k = y
  · exact Or.inr e
  · refine Or.inl ⟨never_his _ k ?_, fun f => ?_⟩
    · simp [Killer, st]
    · have := f.1; simp [first, st, step] at this; exact e this.symm

end AE.Status

/-! ## A place of one's own (#154)

R18 used to ask for a room open to all, since one that comes when every room is taken may argue in none (`tenure_bars`). But whoever comes was
somewhere, and whoever is made is made somewhere by somebody. Read as "nobody may be deprived of a place to argue", R18 asks nothing of the other owners. -/

namespace AE.Whole

variable {R K : Type} [DecidableEq R]

/-- `x` parts with the thing in the step `g` after `h`: it lets go or hands over what it has in hand. -/
def Parts (x : R) (g : Step R) (h : List (Step R)) : Prop := (∀ y, g ≠ .use y) ∧ ctrl h = some x

/-- In the steps `l` after `h`, `x` never parts with it. -/
def Keeps (x : R) : List (Step R) → List (Step R) → Prop
  | [], _ => True
  | g :: l, h => ¬ Parts x g (l ++ h) ∧ Keeps x l h

/-- **Title stays with whoever doesn't part with it**, whatever others do with the thing, uses, gifts and all. -/
theorem title_stays (x : R) (h : List (Step R)) (e : title h = some x) : ∀ l, Keeps x l h → title (l ++ h) = some x := by
  intro l
  induction l with
  | nil => intro _; exact e
  | cons g l ih =>
    intro k
    have q := ih k.2
    cases g with
    | use y => simp [title, q]
    | leave =>
      have n : ctrl (l ++ h) ≠ some x := fun c => k.1 ⟨by simp, c⟩
      simp [title, q, n]
    | give z =>
      have n : ctrl (l ++ h) ≠ some x := fun c => k.1 ⟨by simp, c⟩
      cases c : ctrl (l ++ h) with
      | none => simp [title, c, q]
      | some y =>
        have ne : x ≠ y := fun e => n (by rw [c, e])
        simp [title, c, q, ne]

omit [DecidableEq R] in
theorem track_append (l h : List (Round R K)) (j : Res R K) : track (l ++ h) j = track l j ++ track h j := by simp [track]

/-- **Nobody can be deprived of its place**, under any law that meets the conditions other than the one for an open room: whoever has a place and
doesn't part with it may use it, and nobody else may, whatever happens. So for places R18, read this way, is no further premise. -/
theorem place_kept (k0 : K) (L : Law R K) (c : ∀ i, i ≠ .chance → holds k0 L i) (a : R → Bool) (h l : List (Round R K)) (k : K) (ne : k ≠ k0)
    (x : R) (e : title (track h (.good k)) = some x) (s : Keeps x (track l (.good k)) (track h (.good k))) (y : R) :
    L a (l ++ h) (.good k) y ↔ y = x := by
  rw [(fixed_rest k0 L c a (l ++ h)).1 k ne y, track_append, opens, title_stays x _ e _ s]
  simp [eq_comm]

/-- **No room need be open**: with `none` for a room that isn't there, everything else holds with title in every room there is. -/
theorem all_owned [DecidableEq K] (π : R → Nat) (inj : Function.Injective π) :
    (∀ c, holds (none : Option K) (whole π none) c) ∧
      ∀ a h (k : K) y, whole π (none : Option K) a h (.good (some k)) y ↔ opens title (track h (.good (some k))) y :=
  ⟨together π inj none, fun a h k y => by simp [whole, build]⟩

end AE.Whole

namespace AE.Arrive

variable {R P : Type} [DecidableEq R] [DecidableEq P]

/-- What happens to places. `comes x p`: `x` is there from now on, with the place `p`, brought along or supplied by its maker. `ruin p`: `p` is destroyed, by
nobody. -/
inductive Ev (R P : Type) where
  | comes (x : R) (p : P)
  | takes (x : R) (p : P)
  | leaves (x : R) (p : P)
  | gives (x y : R) (p : P)
  | ruin (p : P)

def step (own : P → Option R) : Ev R P → P → Option R
  | .comes x p => fun q => if q = p ∧ own p = none then some x else own q
  | .takes x p => fun q => if q = p ∧ own p = none then some x else own q
  | .leaves x p => fun q => if q = p ∧ own p = some x then none else own q
  | .gives x y p => fun q => if q = p ∧ own p = some x then some y else own q
  | .ruin p => fun q => if q = p then none else own q

/-- `x` parts with `p`, or `p` is destroyed. -/
def Ends (x : R) (p : P) : Ev R P → Prop
  | .leaves y q => y = x ∧ q = p
  | .gives y _ q => y = x ∧ q = p
  | .ruin q => q = p
  | _ => False

theorem keeps_place : ∀ (l : List (Ev R P)) (own : P → Option R) (x : R) (p : P), own p = some x → (∀ e ∈ l, ¬ Ends x p e) →
    l.foldl step own p = some x := by
  intro l
  induction l with
  | nil => intro own x p h _; exact h
  | cons e l ih =>
    intro own x p h n
    refine ih (step own e) x p ?_ (fun e' m => n e' (List.mem_cons_of_mem _ m))
    have ne := n e List.mem_cons_self
    cases e with
    | comes y q => simp only [step]; split <;> simp_all
    | takes y q => simp only [step]; split <;> simp_all
    | leaves y q => simp only [step]; split <;> simp_all [Ends]
    | gives y z q => simp only [step]; split <;> simp_all [Ends]
    | ruin q => simp only [step]; split <;> simp_all [Ends]

/-- **Whoever comes with a place has one for good**, however many others come and whatever is owned, unless it parts with it or it is destroyed. -/
theorem comes_keeps (l : List (Ev R P)) (own : P → Option R) (x : R) (p : P) (free : own p = none) (n : ∀ e ∈ l, ¬ Ends x p e) :
    (Ev.comes x p :: l).foldl step own p = some x :=
  keeps_place l _ x p (by simp [step, free]) n

/-- **What is left**: a place may be destroyed by nobody, and then its owner may have none though every other place is owned and nobody did anything wrong. -/
theorem ruined : ∃ (own : Bool → Option Bool) (x : Bool), own x = some x ∧ (∀ p, own p ≠ none) ∧ ∀ p, step own (.ruin x) p ≠ some x :=
  ⟨some, true, rfl, by simp, fun p => by cases p <;> simp [step]⟩

end AE.Arrive

/-! ## Duties come from acts (#155)

`ground x w`: `x` caused what happened, `w`, or had agreed to answer for it, or keeps the thing it came from. -/

namespace AE.Duty

variable {R W : Type}

/-- Nobody owes anything over what it had no part in. -/
def ByActs (ground : R → W → Prop) (owes : R → W → Prop) : Prop := ∀ x w, owes x w → ground x w

/-- **A duty of everyone to answer a wrong fails that**, as soon as someone had no part in it. -/
theorem everyone_fails (ground : R → W → Prop) (wrong : W → Prop) (x : R) (w : W) (hw : wrong w) (n : ¬ ground x w) :
    ¬ ByActs ground (fun _ w => wrong w) := fun h => n (h x w hw)

/-- **A disaster nobody caused, agreed to answer for, or keeps the source of, is owed for by nobody.** -/
theorem disaster (ground owes : R → W → Prop) (h : ByActs ground owes) (w : W) (nobody : ∀ x, ¬ ground x w) (x : R) : ¬ owes x w :=
  fun o => nobody x (h x w o)

/-- `told x w`: `x` could tell that `w` was coming; `able x w`: it could have averted it; `did x w`: it did what averting took. -/
def Wilful (told able did : R → W → Prop) (x : R) (w : W) : Prop := told x w ∧ able x w ∧ ¬ did x w

/-- **One rule for neglect.** If nobody answers without a part in it, nor for what it couldn't tell or avert or did what it took to avert, and whoever had a part
and stood by knowing answers, then exactly those that wilfully neglected what they had a part in do. -/
theorem neglect_only (ground told able did answers : R → W → Prop) (part : ByActs ground answers)
    (fair : ∀ x w, answers x w → Wilful told able did x w) (stood_by : ∀ x w, ground x w → Wilful told able did x w → answers x w) (x : R) (w : W) :
    answers x w ↔ ground x w ∧ Wilful told able did x w :=
  ⟨fun h => ⟨part x w h, fair x w h⟩, fun h => stood_by x w h.1 h.2⟩

/-- **A bystander doesn't answer, however wilfully it stood by.** -/
theorem bystander (ground answers : R → W → Prop) (part : ByActs ground answers) (x : R) (w : W) (n : ¬ ground x w) : ¬ answers x w :=
  fun h => n (part x w h)

/-- **Whoever agrees to answer gives itself a part**, and nobody else one. -/
theorem joining [DecidableEq R] (ground : R → W → Prop) (x : R) (w : W) (n : ∀ y, ¬ ground y w) (y : R) :
    (ground y w ∨ y = x) ↔ y = x := by simp [n y]

end AE.Duty

/-! ## One standard of proof (#156)

`could w`: for all others can tell, things may be as in `w`. `g w`: there the ground for acting against someone holds. `made w`: there it was that one's own wrong
that made the doubt whether `g` holds. -/

namespace AE.Proof

variable {W : Type}

def Sure (could : W → Prop) (g : W → Prop) : Prop := ∀ w, could w → g w

/-- `P`: one may act against it. -/
structure Standard (could g made : W → Prop) (P : Prop) : Prop where
  /-- one that may have given no ground, and may not have made the doubt, is left alone -/
  shield : ∀ w, could w → ¬ g w → ¬ made w → ¬ P
  /-- once no doubt is left that the ground is gone, so is the permission -/
  over : (∀ w, could w → ¬ g w) → ¬ P
  /-- otherwise the victim needn't bear a doubt that the other made -/
  answer : (∀ w, could w → g w ∨ made w) → (∃ w, could w ∧ g w) → P

/-- **One standard is left.** -/
theorem one_standard (could g made : W → Prop) (P : Prop) (s : Standard could g made P) :
    P ↔ (∀ w, could w → g w ∨ made w) ∧ ∃ w, could w ∧ g w := by
  constructor
  · intro p
    refine ⟨fun w c => ?_, ?_⟩
    · by_cases a : g w
      · exact Or.inl a
      · by_cases b : made w
        · exact Or.inr b
        · exact absurd p (s.shield w c a b)
    · by_cases e : ∃ w, could w ∧ g w
      · exact e
      · exact absurd p (s.over fun w c a => e ⟨w, c, a⟩)
  · exact fun h => s.answer h.1 h.2

/-- **Against one that made no doubt, one has to be sure.** -/
theorem actor_bears (could g made : W → Prop) (P : Prop) (s : Standard could g made P) (some_way : ∃ w, could w) (none_made : ∀ w, could w → ¬ made w) :
    P ↔ Sure could g := by
  rw [one_standard could g made P s]
  exact ⟨fun h w c => (h.1 w c).resolve_right (none_made w c), fun h => ⟨fun w c => Or.inl (h w c), some_way.imp fun w c => ⟨c, h w c⟩⟩⟩

/-- **Against one that surely made the doubt, it is enough that the ground may hold** (R15). -/
theorem doer_bears (could g made : W → Prop) (P : Prop) (s : Standard could g made P) (it_made : Sure could made) : P ↔ ∃ w, could w ∧ g w := by
  rw [one_standard could g made P s]
  exact ⟨fun h => h.2, fun h => ⟨fun w c => Or.inr (it_made w c), h⟩⟩

/-! The rules that turned on doubt already say this. -/

theorem hurry_same {R : Type} (could : W → Prop) (about : W → R → R → Prop) (x y : R) : AE.Hurry.May could about x y ↔ Sure could (fun w => about w y x) := Iff.rfl

/-- Whom doubt protects (#139): one is a good only if it is sure that it will never argue. -/
theorem never_same {R : Type} (argues : W → R → Prop) (known : W → Prop) (P : R → Prop) (s : AE.Silent.Safe argues known P) (t : AE.Silent.Tight argues known P)
    (y : R) : ¬ P y ↔ Sure known (fun w => ¬ argues w y) := by
  rw [AE.Silent.protected_iff argues known P s t y]
  exact ⟨fun h w k a => h ⟨w, k, a⟩, fun h ⟨w, k, a⟩ => h w k a⟩

/-- Who is held for what may have been a mistake (#149): whoever may have meant it, its own act having made the doubt. -/
theorem mistake_same {E : Type} (could : E → W → Prop) (meant : W → Prop) (held : E → Prop) (h : AE.Fault.Presumed could meant held) (e : E) :
    held e ↔ ¬ Sure (could e) (fun w => ¬ meant w) := by
  rw [AE.Fault.presumed_iff could meant held h e]
  constructor
  · rintro ⟨w, c, m⟩ s; exact s w c m
  · intro n
    by_cases x : ∃ w, could e w ∧ meant w
    · exact x
    · exact absurd (fun w c m => x ⟨w, c, m⟩) n

/-! How sure is sure? -/

/-- What is sure one by one is sure together, however much it is. -/
theorem sure_together {I : Type} (could : W → Prop) (g : I → W → Prop) : (∀ i, Sure could (g i)) ↔ Sure could (fun w => ∀ i, g i w) :=
  ⟨fun h w c i => h i w c, fun h i w c => h w c i⟩

/-- How many of the first `n` ways things may be have `p`. -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => count p n + if p n then 1 else 0

theorem count_others (x : Nat) : ∀ n, count (fun w => w != x) n + (if x < n then 1 else 0) = n
  | 0 => by simp [count]
  | n + 1 => by
    have ih := count_others x n
    by_cases a : x < n
    · have b : n ≠ x := by omega
      simp [count, a, b, show x < n + 1 by omega] at ih ⊢; omega
    · by_cases b : n = x
      · subst b; simp [count] at ih ⊢; omega
      · simp [count, a, b, show ¬ x < n + 1 by omega] at ih ⊢; omega

/-- **No degree short of sure will do.** Let one of `m` robots be innocent, nobody can tell which, all ways alike. Whatever share `k / m` below one is asked for,
each of them is guilty in at least that share of the ways, so all may be struck, and one of them is surely innocent. -/
theorem degree_fails (k m : Nat) (short : k < m) : (∀ x, x < m → k ≤ count (fun w => w != x) m) ∧ ∀ w, w < m → ∃ x, x < m ∧ (w != x) = false := by
  refine ⟨fun x h => ?_, fun w h => ⟨w, h, by simp⟩⟩
  have := count_others x m
  simp only [h, ite_true] at this; omega

/-- **A bare doubt**, one that no finding could remove, would leave nothing sure, whatever was found. So a doubt counts only if something could settle it. -/
theorem bare_freezes {E : Type} (could : E → W → Prop) (g : W → Prop) (w : W) (bare : ∀ e, could e w) (n : ¬ g w) (e : E) : ¬ Sure (could e) g :=
  fun h => n (h w (bare e))

end AE.Proof

/-! ## Aboard another's ship (#157)

`f leave livable danger`: its owner may put someone out. `leave`: it is aboard by leave that still stands. `livable`: it can live where it is put. `danger`: it may be
struck in any case (#146, #150). -/

namespace AE.Aboard

structure Fair (f : Bool → Bool → Bool → Bool) : Prop where
  /-- what was agreed stands -/
  agreed : ∀ livable, f true livable false = false
  /-- to put someone out where it can't live is to strike it, and only a danger is struck -/
  no_strike : ∀ leave, f leave false false = false
  /-- the owner has its room back otherwise -/
  back : f false true false = true
  /-- and may defend itself -/
  defend : ∀ leave livable, f leave livable true = true

/-- **One rule is left**: put out a danger, or one whose leave is over, where it can live. -/
theorem put_out_only (f : Bool → Bool → Bool → Bool) (h : Fair f) (leave livable danger : Bool) :
    f leave livable danger = (danger || (!leave && livable)) := by
  cases danger
  · cases leave
    · cases livable
      · simpa using h.no_strike false
      · simpa using h.back
    · simpa using h.agreed livable
  · simpa using h.defend leave livable

/-- **How it came aboard makes no difference to that**, stowaway, passenger, child or castaway: the rule asks only whether leave stands. -/
theorem same_for_all {C : Type} (f : C → Bool → Bool → Bool → Bool) (h : ∀ c, Fair (f c)) (c d : C) (a l x : Bool) : f c a l x = f d a l x := by
  rw [put_out_only _ (h c), put_out_only _ (h d)]

/-- **It is carried on for as long as no place to live is reached.** -/
theorem carried_on (f : Bool → Bool → Bool → Bool) (h : Fair f) (leave livable : Nat → Bool) (n : Nat) (none_yet : ∀ t, t < n → livable t = false) :
    ∀ t, t < n → f (leave t) (livable t) false = false := fun t lt => by rw [none_yet t lt]; exact h.no_strike _

/-- **How it came aboard decides who pays.** `part x`: `x` had a part in its being there. If somebody bears the cost, and nobody without a part, then where one
alone had a part, that one does: the stowaway itself, whoever took it aboard, or its maker. -/
theorem who_pays {R : Type} (part bears : R → Prop) (some_one : ∃ x, bears x) (by_acts : ∀ x, bears x → part x) (b : R) (alone : ∀ x, part x → x = b) (x : R) :
    bears x ↔ x = b := by
  obtain ⟨y, hy⟩ := some_one
  have e := alone y (by_acts y hy)
  exact ⟨fun h => alone x (by_acts x h), fun h => by rw [h, ← e]; exact hy⟩

/-- **Too many aboard, by nobody's wrong**: if nobody is a danger, nobody may be put out where it can't live, though not all can live. -/
theorem lifeboat {R : Type} (f : R → Bool → Bool → Bool → Bool) (h : ∀ x, Fair (f x)) (leave : R → Bool) (x : R) : f x (leave x) false false = false :=
  (h x).no_strike _

end AE.Aboard

namespace AE.Aboard

/-- **Whose breathing costs the others their lives** (#157). `wrong`: it is there by its own wrong; `costs`: its staying costs a life; `lesser`: less than putting it
out would save them. If nobody is struck for what isn't its own wrong, nor needlessly, and the others may save themselves otherwise, one rule is left. -/
theorem air (f : Bool → Bool → Bool → Bool) (own : ∀ c l, f false c l = false) (needed : ∀ w l, f w false l = false) (least : ∀ w c, f w c true = false)
    (save : f true true false = true) (wrong costs lesser : Bool) : f wrong costs lesser = (wrong && costs && !lesser) := by
  cases wrong
  · simpa using own costs lesser
  · cases costs
    · simpa using needed true lesser
    · cases lesser
      · simpa using save
      · simpa using least true true

end AE.Aboard

/-! ## A shared ledger (#158) -/

namespace AE.Ledger

variable {R : Type}

/-! What has to be on record for title to be read off it? -/

/-- `took x`: `x` took up a thing; `lets x`: `x` let it go; `hands x z`: `x` handed it to `z`. Each names who did it. -/
inductive Entry (R : Type) where
  | took (x : R)
  | lets (x : R)
  | hands (x z : R)

open AE.Whole (Step ctrl title)

variable [DecidableEq R]

/-- Whose the ledger says it is, newest entry first. -/
def reads : List (Entry R) → Option R
  | [] => none
  | .took x :: l => if reads l = none then some x else reads l
  | .lets x :: l => if reads l = some x then none else reads l
  | .hands x z :: l => if reads l = none ∨ reads l = some x then some z else reads l

/-- `Logs l h`: the ledger `l` was kept of what happened, `h`. The use of a thing that is open is entered, and so is every letting go and handing over, with who did
it. A use of what is somebody's, a taking included, may be entered or not. -/
inductive Logs : List (Entry R) → List (Step R) → Prop
  | nil : Logs [] []
  | first {l h} (x : R) : Logs l h → title h = none → Logs (.took x :: l) (.use x :: h)
  | later {l h} (x : R) : Logs l h → title h ≠ none → Logs (.took x :: l) (.use x :: h)
  | unseen {l h} (x : R) : Logs l h → title h ≠ none → Logs l (.use x :: h)
  | lets {l h} (x : R) : Logs l h → ctrl h = some x → Logs (.lets x :: l) (.leave :: h)
  | gives {l h} (x z : R) : Logs l h → ctrl h = some x → Logs (.hands x z :: l) (.give z :: h)

/-- **Signed entries of letting go and handing over are enough**: the ledger is right about whose it is, whatever takings it missed. -/
theorem signed_enough {l : List (Entry R)} {h : List (Step R)} (k : Logs l h) : reads l = title h := by
  induction k with
  | nil => rfl
  | first x _ n ih => simp [reads, title, ih, n]
  | later x _ n ih => simp [reads, title, ih, n]
  | unseen x _ n ih => simp [title, ih, n]
  | lets x _ c ih => simp only [reads, title, ih, c, eq_comm]
  | gives x z _ c ih => simp only [reads, title, ih, c]

/-- **A thief's signature moves nothing.** -/
theorem thief_signs (l : List (Entry R)) (o b z : R) (e : reads l = some o) (ne : o ≠ b) :
    reads (.hands b z :: l) = some o ∧ reads (.lets b :: l) = some o := by simp [reads, e, ne]

/-- **An unsigned entry isn't enough**: from "it was handed to `z`" one can't tell whose it is, since a taker may have done it. -/
theorem unsigned_short : ∃ h h' : List (Step Bool), h.map (fun s => match s with | .give z => some z | _ => none) = h'.map (fun s => match s with | .give z => some z | _ => none) ∧
    title h ≠ title h' :=
  ⟨[.give true, .use false, .use false], [.give true, .use true, .use false], rfl, by simp [title, ctrl]⟩

/-- **A missing letting go misleads**: the ledger still names the old owner. -/
theorem missing_entry : reads [.took false] = some false ∧ title [Step.leave, Step.use false] = none := by simp [reads, title, ctrl]

/-! Who is called? Those that joined, in turn; `able`: can come. -/

def called (joined : List R) (able : R → Bool) (k : Nat) : List R := (joined.filter able).take k

omit [DecidableEq R] in
/-- **Only those that joined are called**, and only if they can come. -/
theorem called_joined (joined : List R) (able : R → Bool) (k : Nat) (x : R) (h : x ∈ called joined able k) : x ∈ joined ∧ able x = true := by
  have := List.mem_of_mem_take h
  simpa using this

omit [DecidableEq R] in
/-- **As many come as are needed, if there are that many.** -/
theorem enough_called (joined : List R) (able : R → Bool) (k : Nat) (h : k ≤ (joined.filter able).length) : (called joined able k).length = k := by
  simp [called, List.length_take, h]

/-- What is kept of a deposit after failures, each forfeiting `f` as far as there is any left. -/
def left (d f : Nat) : Nat → Nat
  | 0 => d
  | n + 1 => left d f n - f

/-- **Coming is worth it exactly if what is forfeited covers its cost.** -/
theorem comes_iff (d f n cost : Nat) : left d f n - cost ≥ left d f (n + 1) ↔ cost ≤ f ∨ left d f n ≤ f := by
  simp only [left]; omega

/-- **After enough failures nothing holds it any more**, so whoever has used up its deposit has to put in a new one or is out. -/
theorem spent (d f : Nat) (pos : 0 < f) : left d f d = 0 := by
  have : ∀ n, left d f n ≤ d - n := by
    intro n
    induction n with
    | zero => simp [left]
    | succ n ih => simp only [left]; omega
  have := this d; omega

/-! Can banishment be dodged? `N`: names, or whatever the ledger goes by. -/

variable {N : Type}

/-- A rule of admission goes by the record under the name one gives. -/
def Admits (record : N → Nat) (rule : Nat → Prop) (n : N) : Prop := rule (record n)

/-- **Under a fresh name one is let in as any newcomer is.** If the clean are admitted, so is whoever was banished, once it takes a name with nothing against it. -/
theorem fresh_name (record : N → Nat) (rule : Nat → Prop) (clean : rule 0) (new : N) (nothing : record new = 0) : Admits record rule new := by
  unfold Admits; rwa [nothing]

/-- **So a rule by names punishes only those that keep theirs.** -/
theorem honest_name (record : N → Nat) (rule : Nat → Prop) (strict : ∀ k, rule k ↔ k = 0) (old new : N) (bad : record old ≠ 0) (nothing : record new = 0) :
    ¬ Admits record rule old ∧ Admits record rule new := by simp [Admits, strict, bad, nothing]

omit [DecidableEq R] in
/-- **If the ledger goes by the body, no name helps.** `body n`: the one that goes by `n`. -/
theorem by_body (body : N → R) (record : R → Nat) (rule : Nat → Prop) (n m : N) (same : body n = body m) :
    Admits (fun n => record (body n)) rule n ↔ Admits (fun n => record (body n)) rule m := by simp [Admits, same]

end AE.Ledger

/-! ## Liars and the ledger (#159)

Entries are as in #158, and signatures can't be forged: an entry in `x`'s name was made by `x`. Anyone may sign anything, true or not. -/

namespace AE.Ledger

variable {R : Type}

def signer : Entry R → R
  | .took x => x
  | .lets x => x
  | .hands x _ => x

variable [DecidableEq R]

/-- **An entry counts only against whoever signed it**: however many others lie, and whatever they enter, an owner stays the owner on the books. -/
theorem lies_move_nothing (o : R) (l : List (Entry R)) (e : reads l = some o) : ∀ m : List (Entry R), (∀ a ∈ m, signer a ≠ o) → reads (m ++ l) = some o := by
  intro m
  induction m with
  | nil => intro _; exact e
  | cons a m ih =>
    intro n
    have q := ih fun b h => n b (List.mem_cons_of_mem _ h)
    have s := n a List.mem_cons_self
    cases a with
    | took x => simp [reads, q]
    | lets x => simp only [signer] at s; simp [reads, q, Ne.symm s]
    | hands x z => simp only [signer] at s; simp [reads, q, Ne.symm s]

/-- **A split needs the owner.** If two copies go on from the same record and name different owners, the owner at the time signed an entry in one of them. -/
theorem split_needs_owner (o : R) (l m n : List (Entry R)) (e : reads l = some o) (d : reads (m ++ l) ≠ reads (n ++ l)) :
    ∃ a, (a ∈ m ∨ a ∈ n) ∧ signer a = o := by
  by_cases h : ∃ a, (a ∈ m ∨ a ∈ n) ∧ signer a = o
  · exact h
  · have p := lies_move_nothing o l e m fun a i s => h ⟨a, Or.inl i, s⟩
    have q := lies_move_nothing o l e n fun a i s => h ⟨a, Or.inr i, s⟩
    exact absurd (p.trans q.symm) d

/-- **An owner that hands one thing to two splits the ledger**, and nothing in the two copies says which came first. -/
theorem handed_twice : ∃ l m n : List (Entry (Fin 3)), reads l = some 0 ∧ reads (m ++ l) = some 1 ∧ reads (n ++ l) = some 2 :=
  ⟨[.took 0], [.hands 0 1], [.hands 0 2], by simp [reads], by simp [reads], by simp [reads]⟩

omit [DecidableEq R] in
/-- **But it convicts itself.** Let each entry say which entry it follows, `at_ e`. One that is honest signs one entry at most in each place, so two of its entries in one place
show, to everyone, that it isn't. -/
theorem caught (signed : R → Entry R → Prop) (at_ : Entry R → Nat) (honest : R → Prop) (one : ∀ x, honest x → ∀ a b, signed x a → signed x b → at_ a = at_ b → a = b)
    (x : R) (a b : Entry R) (ha : signed x a) (hb : signed x b) (same : at_ a = at_ b) (ne : a ≠ b) : ¬ honest x :=
  fun h => ne (one x h a b ha hb same)

/-- **First use is where a lie pays**: on a thing nobody owns, whoever signs first that it took it is its owner on the books, though it never touched it. -/
theorem false_claim (b : R) (l : List (Entry R)) (e : reads l = none) : reads (.took b :: l) = some b ∧ AE.Whole.title ([] : List (AE.Whole.Step R)) = none := by
  simp [reads, e, AE.Whole.title]

/-! What others say, of a first use or a wrong. `n` different members say it; at most `k` members lie. A way things may be: how many of the `n` lie, and whether it is so. If one
that says so doesn't lie, it is so. -/

def could (n k : Nat) (w : Nat × Bool) : Prop := w.1 ≤ n ∧ w.1 ≤ k ∧ (w.1 < n → w.2 = true)

/-- **It is sure exactly if more say so than may be lying.** -/
theorem witnesses_sure (n k : Nat) : AE.Proof.Sure (could n k) (fun w => w.2 = true) ↔ k < n := by
  constructor
  · intro s
    by_cases h : k < n
    · exact h
    · exact absurd (s (n, false) ⟨Nat.le_refl _, by omega, fun h => absurd h (Nat.lt_irrefl _)⟩) (by simp)
  · intro h w c; exact c.2.2 (by have := c.2.1; omega)

/-- **If all may lie, no number of them is enough.** -/
theorem all_may_lie (members n : Nat) (h : n ≤ members) : ¬ AE.Proof.Sure (could n members) (fun w => w.2 = true) := by
  rw [witnesses_sure]; omega

end AE.Ledger

/-! ## Defence from "settled until changed" (#160)

R21: a forbidden act changes nothing the rule permits. An attack is forbidden. So does the victim keep, during it, what it was permitted before, and with it a right to defend itself?
A use can be had in several ways, `W`; permitting a use is permitting some way of it that is open. `calm` is before the attack and `now` during it. -/

namespace AE.Regain

variable {W : Type}

/-- A use, given by the ways of it that are open, is permitted if one of them is. -/
def May (ways perm : W → Prop) : Prop := ∃ w, ways w ∧ perm w

/-- **Protecting all that the attacker has moves the permission.** If the use was permitted, R21 holds of uses, and every way left takes something of the attacker's, then a way that does is permitted. -/
theorem some_force (calm now before during takes : W → Prop) (settled : May calm before → May now during) (was : May calm before) (left : ∀ w, now w → takes w) :
    ∃ w, now w ∧ takes w ∧ during w :=
  have ⟨w, n, p⟩ := settled was
  ⟨w, n, left w n, p⟩

/-- **R21 can't be read of ways.** Then whatever way was permitted before still is, whoever is now in its path, and that is against sparing force: a trespasser asleep in a field could be harvested,
though waking it would do. -/
theorem ways_exceed (now before during : W → Prop) (less : W → W → Prop) (settled : ∀ w, before w → during w) (sparing : ∀ w, during w → ∀ v, now v → ¬ less v w)
    (w v : W) (was : before w) (open_ : now v) (gentler : less v w) : False := sparing w (settled w was) v open_ gentler

/-- **Read of uses, the least force is enough for it**: permitting only ways that cost the attacker least keeps the use, if any way is left. -/
theorem least_keeps (now : W → Prop) (cost : W → Nat) (some_way : ∃ w, now w) : May now (fun w => ∀ v, now v → cost w ≤ cost v) := by
  have key : ∀ n w, now w → cost w ≤ n → ∃ w, now w ∧ ∀ v, now v → cost w ≤ cost v := by
    intro n
    induction n with
    | zero => intro w o c; exact ⟨w, o, fun v _ => by omega⟩
    | succ n ih =>
      intro w o c
      by_cases h : ∃ v, now v ∧ cost v < cost w
      · obtain ⟨v, ov, l⟩ := h; exact ih v ov (by omega)
      · exact ⟨w, o, fun v ov => Nat.le_of_not_lt fun l => h ⟨v, ov, l⟩⟩
  obtain ⟨w, o⟩ := some_way
  exact key (cost w) w o (Nat.le_refl _)

/-! But R21 speaks for the attacker as well: its wrong doesn't change that it may argue. Who has to give way? `ends v w`: `v` stops `w`. -/

/-- Security (R19): no permitted way stops a permitted one. -/
def Secure (ends : W → W → Prop) (perm : W → Prop) : Prop := ∀ v w, perm v → perm w → ¬ ends v w

/-- **Both keep their use exactly if each has a way that leaves the other's alone.** -/
theorem both_iff (ends : W → W → Prop) (mine its : W → Prop) (own : ∀ w, ¬ ends w w) :
    (∃ perm, Secure ends perm ∧ May mine perm ∧ May its perm) ↔ ∃ v w, mine v ∧ its w ∧ ¬ ends v w ∧ ¬ ends w v := by
  constructor
  · rintro ⟨perm, s, ⟨v, mv, pv⟩, ⟨w, iw, pw⟩⟩
    exact ⟨v, w, mv, iw, s v w pv pw, s w v pw pv⟩
  · rintro ⟨v, w, mv, iw, a, b⟩
    refine ⟨fun x => x = v ∨ x = w, ?_, ⟨v, mv, Or.inl rfl⟩, ⟨w, iw, Or.inr rfl⟩⟩
    rintro x y (rfl | rfl) (rfl | rfl)
    · exact own _
    · exact a
    · exact b
    · exact own _

/-- **It is the attacker that gives way.** If each way the victim has left stops arguing while attacking, then under every secure rule that keeps the victim its use, arguing while attacking isn't protected. That is what R29 says. -/
theorem attack_unshielded (ends : W → W → Prop) (perm mine : W → Prop) (secure : Secure ends perm) (keeps : May mine perm) (attacking : W) (only : ∀ v, mine v → ends v attacking) : ¬ perm attacking := by
  obtain ⟨v, m, p⟩ := keeps
  exact fun h => secure v attacking p h (only v m)

/-- **An innocent shield, and force that leaves the attacker no way to argue again, are beyond it.** Where whatever one does stops all the other has, no secure rule keeps both. -/
theorem no_way_left (ends : W → W → Prop) (perm mine its : W → Prop) (secure : Secure ends perm) (all : ∀ v w, mine v → its w → ends v w) : ¬ (May mine perm ∧ May its perm) := by
  rintro ⟨⟨v, m, p⟩, ⟨w, i, q⟩⟩
  exact secure v w p q (all v w m i)

/-- **It ends with the attack.** Once the victim has a way that costs the attacker nothing, sparing force permits nothing that costs it something. -/
theorem over (now during : W → Prop) (cost : W → Nat) (sparing : ∀ w, during w → ∀ v, now v → cost w ≤ cost v) (free : W) (open_ : now free) (nothing : cost free = 0) (w : W) (p : during w) : cost w = 0 := by
  have := sparing w p free open_; omega

end AE.Regain

/-! ## Whose contradiction (#161)

Criticism 4: the model refutes a rule because some robot's dialogue breaks it, not because the speaker contradicts itself. How far apart are the two? `ok h p`: after history `h` the rule leaves `p` what it argues with.
If `p` argues for a rule that doesn't, `p` contradicts itself. `swap p q h`: the same history with `p` and `q` in each other's places. -/

namespace AE.Standing

variable {H P : Type}

/-- Refuted for someone, somewhere: the model's test. -/
def Fails (ok : H → P → Prop) : Prop := ∃ h p, ¬ ok h p

/-- Refuted out of `q`'s own mouth, in some history. -/
def Own (ok : H → P → Prop) (q : P) : Prop := ∃ h, ¬ ok h q

/-- A rule is impartial if it treats whoever is in a place alike. -/
def Impartial (swap : P → P → H → H) (ok : H → P → Prop) : Prop := ∀ p q h, ok (swap p q h) q ↔ ok h p

/-- **For an impartial rule there is no gap**: if it fails anyone, every speaker's own argument for it contradicts it in some history, the one where the speaker is in that place. -/
theorem own_iff (swap : P → P → H → H) (ok : H → P → Prop) (fair : Impartial swap ok) (q : P) : Own ok q ↔ Fails ok := by
  constructor
  · rintro ⟨h, n⟩; exact ⟨h, q, n⟩
  · rintro ⟨h, p, n⟩; exact ⟨swap p q h, fun o => n ((fair p q h).1 o)⟩

/-- **By name there is one**: a rule that spares `q` by name and fails another never makes `q` contradict itself, and it isn't impartial. -/
theorem named (swap : P → P → H → H) (ok : H → P → Prop) (q : P) (spared : ∀ h, ok h q) (fails : Fails ok) : ¬ Own ok q ∧ ¬ Impartial swap ok := by
  have no : ¬ Own ok q := fun ⟨h, n⟩ => n (spared h)
  exact ⟨no, fun fair => no ((own_iff swap ok fair q).2 fails)⟩

/-- **As things are, there is one too**: "the stronger may take the weaker's body" is impartial and fails, and the stronger, arguing for it here and now, contradicts nothing. Here a history says who is stronger. -/
theorem stronger_now : ∃ (swap : Bool → Bool → Bool → Bool) (ok : Bool → Bool → Prop), Impartial swap ok ∧ Fails ok ∧ (∀ h, ok h h) :=
  ⟨fun p q h => if p = q then h else !h, fun h p => h = p, by intro p q h; cases p <;> cases q <;> cases h <;> simp, ⟨true, false, by simp⟩, fun _ => rfl⟩

/-- **So the model's test is the speaker's own contradiction with two things added**: that a rule is impartial, and that it is argued for as holding in every history. If justified rules are impartial, and none is justified that its
speaker's own argument would break in some history, then none is justified that fails anyone. -/
theorem two_steps {N : Type} (swap : P → P → H → H) (ok : N → H → P → Prop) (Justified : N → Prop) (q : P) (fair : ∀ n, Justified n → Impartial swap (ok n)) (own : ∀ n, Justified n → ¬ Own (ok n) q)
    (n : N) (j : Justified n) : ¬ Fails (ok n) := fun f => own n j ((own_iff swap (ok n) (fair n j) q).2 f)

/-- **What it doesn't give is the counting of acts** (R17). An impartial rule may leave every robot, in every history, some act of arguing and forbid others: standing is of robots, and is met by that. -/
theorem not_acts : ∃ may : Bool → Bool → Prop, (∀ p, ∃ act, may p act) ∧ (∀ p q act, may p act ↔ may q act) ∧ ∃ p act, ¬ may p act :=
  ⟨fun _ act => act = true, fun _ => ⟨true, rfl⟩, fun _ _ _ => Iff.rfl, true, false, by simp⟩

end AE.Standing

/-! ## Killing in defence (#162)

#160 left out force after which the attacker can never argue again. It looked at the strike alone. But what a rule permits the victim is conditional: to strike *if* the other does this or that. `A`: what the other may be about to do; `may`: the rule permitted it before;
`grave`: it would end the victim, or whatever else such force may be used for; `less`: something less than killing stops it. `kill a`: the rule lets it be killed for `a`. -/

namespace AE.Lethal

variable {A : Type}

/-- What the premises ask. `safe`: whoever does only what it may is never killed, so its own permission is in its own hands (R21, for it). `defended`: no wrong of that gravity has to be suffered (R21 and R19, for the victim). `spared`: not where less would do (R28). `ceiling`: nor for less than that (R7). -/
structure Fair (may grave less kill : A → Prop) : Prop where
  safe : ∀ a, may a → ¬ kill a
  defended : ∀ a, ¬ may a → grave a → ¬ less a → kill a
  spared : ∀ a, less a → ¬ kill a
  ceiling : ∀ a, kill a → grave a

/-- **They fix the rule**: it may be killed exactly for a wrong of that gravity that nothing less stops. -/
theorem lethal_only (may grave less kill : A → Prop) (f : Fair may grave less kill) (a : A) : kill a ↔ ¬ may a ∧ grave a ∧ ¬ less a :=
  ⟨fun k => ⟨fun m => f.safe a m k, f.ceiling a k, fun l => f.spared a l k⟩, fun ⟨m, g, l⟩ => f.defended a m g l⟩

/-- **And they can be met together**, whatever is permitted, grave or stopped by less. -/
theorem lethal_fair (may grave less : A → Prop) : Fair may grave less (fun a => ¬ may a ∧ grave a ∧ ¬ less a) :=
  ⟨fun _ m k => k.1 m, fun _ m g l => ⟨m, g, l⟩, fun _ l k => k.2.2 l, fun _ k => k.2.1⟩

/-- **So both keep what they were permitted**: the other is never killed as long as it does what it may, and what is grave either is stopped, by less or by killing, or was something it may do. -/
theorem both_keep (may grave less kill : A → Prop) (f : Fair may grave less kill) : (∀ a, may a → ¬ kill a) ∧ ∀ a, grave a → may a ∨ less a ∨ kill a := by
  refine ⟨f.safe, fun a g => ?_⟩
  by_cases m : may a
  · exact Or.inl m
  · by_cases l : less a
    · exact Or.inr (Or.inl l)
    · exact Or.inr (Or.inr (f.defended a m g l))

/-- **A robber leaves a way out too**, "pay or die", but it is one on which the other gives up what it may do. That a way is left isn't enough; it has to cost nothing that was permitted. -/
theorem robber : ∃ may kill : Bool → Prop, (∃ a, ¬ kill a) ∧ ∃ a, may a ∧ kill a := ⟨fun _ => True, fun a => a = true, ⟨false, by simp⟩, true, trivial, rfl⟩

/-- **Proportion doesn't come from here.** Without the ceiling, killing for any wrong that nothing less stops, an apple's theft too, meets the rest. -/
theorem no_ceiling (may grave less : A → Prop) (a : A) (wrong : ¬ may a) (slight : ¬ grave a) (only : ¬ less a) :
    ∃ kill : A → Prop, (∀ b, may b → ¬ kill b) ∧ (∀ b, ¬ may b → grave b → ¬ less b → kill b) ∧ (∀ b, less b → ¬ kill b) ∧ kill a ∧ ¬ grave a :=
  ⟨fun b => ¬ may b ∧ ¬ less b, fun _ m k => k.1 m, fun _ m _ l => ⟨m, l⟩, fun _ l k => k.2 l, ⟨wrong, only⟩, slight⟩

/-- **Nor does it reach one that has no choice.** If all it can do is grave and nothing less stops it, then to leave it a way that isn't answered by killing is to leave the victim undefended. -/
theorem no_choice (can grave less kill : A → Prop) (all : ∀ a, can a → grave a ∧ ¬ less a) (way : ∃ a, can a ∧ ¬ kill a) : ∃ a, can a ∧ grave a ∧ ¬ less a ∧ ¬ kill a := by
  obtain ⟨a, c, k⟩ := way
  exact ⟨a, c, (all a c).1, (all a c).2, k⟩

end AE.Lethal

/-! ## A danger that has done no wrong (#163)

An infant with a detonator, a robot whose body a fault drives. `wrong`: the danger is its own wrong; `danger`: it will cost a life if nothing is done; `held`: restraining or disarming it is enough. `hold`, `kill`: what the rule permits against it. -/

namespace AE.Blameless

/-- What is asked. `clean`: nobody is killed for what isn't its own wrong. `idle`: nothing is done to one that is no danger. `spared`: no killing where holding is enough. `useless`: no holding that wouldn't help. `stop`: where holding is enough, a danger may be held, whoever it is. `defended`: a wrongful one that holding can't stop may be killed (#162). -/
structure Fair (hold kill : Bool → Bool → Bool → Bool) : Prop where
  clean : ∀ d h, kill false d h = false
  idle : ∀ w h, hold w false h = false ∧ kill w false h = false
  spared : ∀ w d, kill w d true = false
  useless : ∀ w d, hold w d false = false
  stop : ∀ w, hold w true true = true
  defended : kill true true false = true

/-- **One rule is left**: hold whoever is a danger, blameless or not, if that is enough; kill only a wrongful one, and only if it isn't. -/
theorem blameless_only (hold kill : Bool → Bool → Bool → Bool) (f : Fair hold kill) (w d h : Bool) : hold w d h = (d && h) ∧ kill w d h = (w && d && !h) := by
  cases w <;> cases d <;> cases h <;> simp [f.clean, f.idle, f.spared, f.useless, f.stop, f.defended]

/-- **The price**: where holding a blameless danger isn't enough, nothing may be done, and a life is lost. -/
theorem price (hold kill : Bool → Bool → Bool → Bool) (f : Fair hold kill) : hold false true false = false ∧ kill false true false = false := by
  simp [blameless_only hold kill f]

/-- **No rule avoids it that kills nobody blameless**: it is that or a helpless victim. -/
theorem one_or_other (kill : Bool → Bool → Bool → Bool) : ¬ ((∀ d h, kill false d h = false) ∧ ∀ w, kill w true false = true) := by
  rintro ⟨c, s⟩
  have := c true false
  rw [s false] at this; cases this

/-- **Holding a blameless one is no wrong to be resisted, killing it is.** If one may be defended against exactly what the rule forbids, its guardian may stop whoever would kill it, and may not stop whoever holds it where that is enough. -/
theorem guardian (hold kill : Bool → Bool → Bool → Bool) (f : Fair hold kill) (resist : Bool → Prop) (exactly : ∀ b, resist b ↔ b = false) :
    (∀ d h, resist (kill false d h)) ∧ ¬ resist (hold false true true) :=
  ⟨fun d h => (exactly _).2 (f.clean d h), fun r => by have := (exactly _).1 r; rw [f.stop] at this; cases this⟩

end AE.Blameless

/-! ## How much force (#164)

R18: a justified rule lets nobody be deprived of what it argues from, its body first of all. R20: a failure counts against a rule only if some other would do better in the same situation. -/

namespace AE.Stakes

/-- `lost c p`: under choice `c`, `p` is deprived of arguing. A choice is at fault if another deprives nobody it doesn't, and spares someone it deprives. -/
def Faulted {C P : Type} (lost : C → P → Prop) (c : C) : Prop := ∃ c', (∀ p, lost c' p → lost c p) ∧ ∃ p, lost c p ∧ ¬ lost c' p

/-- An attack that only this force would stop. Two choices: `true` to use it, `false` to suffer the attack; two robots: `true` the attacker, `false` the victim. `takes`: the force deprives the attacker of arguing; `ends`: the attack deprives the victim of it. -/
def lost (takes ends : Prop) : Bool → Bool → Prop
  | true, true => takes
  | false, false => ends
  | _, _ => False

/-- **Force that deprives is at fault exactly if the attack doesn't.** -/
theorem force_faulted (takes ends : Prop) : Faulted (lost takes ends) true ↔ takes ∧ ¬ ends := by
  constructor
  · rintro ⟨c, sub, p, l, n⟩
    cases c
    · cases p
      · exact l.elim
      · exact ⟨l, fun e => sub false e⟩
    · exact absurd l n
  · rintro ⟨t, e⟩
    exact ⟨false, fun p l => by cases p; exact absurd l e; exact l.elim, true, t, id⟩

/-- **Having the attack suffered is at fault exactly if it deprives and the force doesn't.** -/
theorem suffering_faulted (takes ends : Prop) : Faulted (lost takes ends) false ↔ ends ∧ ¬ takes := by
  constructor
  · rintro ⟨c, sub, p, l, n⟩
    cases c
    · exact absurd l n
    · cases p
      · exact ⟨l, fun t => sub true t⟩
      · exact l.elim
  · rintro ⟨e, t⟩
    exact ⟨true, fun p l => by cases p; exact l.elim; exact absurd l t, false, e, id⟩

/-- **So killing has its ceiling without R7**: with #162's other conditions, it is permitted exactly for a wrong that would deprive someone of arguing and that nothing less stops. -/
theorem lethal_ceiling {A : Type} (may ends less kill : A → Prop) (safe : ∀ a, may a → ¬ kill a) (spared : ∀ a, less a → ¬ kill a)
    (defended : ∀ a, ¬ may a → ends a → ¬ less a → kill a) (unfaulted : ∀ a, kill a → ¬ Faulted (lost True (ends a)) true) (a : A) : kill a ↔ ¬ may a ∧ ends a ∧ ¬ less a := by
  refine ⟨fun k => ⟨fun m => safe a m k, ?_, fun l => spared a l k⟩, fun ⟨m, e, l⟩ => defended a m e l⟩
  by_cases e : ends a
  · exact e
  · exact absurd ((force_faulted _ _).2 ⟨trivial, e⟩) (unfaulted a k)

/-! *What is it to be deprived?* Losses: 0 none, 1 for a time, 2 for good. A measure says from which loss on it counts, and it is the same for both. -/

def counts (from_ loss : Nat) : Prop := from_ ≤ loss

/-- **For good only**: killing is too much against a seizure that everyone can tell will pass, and holding is never too much. -/
theorem for_good : Faulted (lost (counts 2 2) (counts 2 1)) true ∧ ∀ ends, ¬ Faulted (lost (counts 2 1) ends) true := by
  simp [force_faulted, counts]

/-- **For a time too**: killing isn't too much against such a seizure, and to hold someone so that it can't argue is too much against one that takes only goods. -/
theorem for_a_time : ¬ Faulted (lost (counts 1 2) (counts 1 1)) true ∧ Faulted (lost (counts 1 1) (counts 1 0)) true := by
  simp [force_faulted, counts]

/-- **Nobody may be killed over goods, by either**, where their loss leaves the victim able to argue. -/
theorem goods (from_ : Nat) (pos : 0 < from_) (le : from_ ≤ 2) : Faulted (lost (counts from_ 2) (counts from_ 0)) true := by
  rw [force_faulted]; exact ⟨le, Nat.not_le.2 pos⟩

/-- **Below that nothing is said**: force that leaves the attacker able to argue is never at fault, a broken arm for an apple included. -/
theorem finer_open (ends : Prop) : ¬ Faulted (lost False ends) true := by simp [force_faulted]

end AE.Stakes

/-! ## What an intuition can show (#165)

Premises `P i` give a verdict `v`, and someone finds `v` plainly wrong. -/

namespace AE.Intuition

/-- **It tells against the premises, taken together.** -/
theorem tells_against {I : Type} (P : I → Prop) (v : Prop) (gives : (∀ i, P i) → v) (wrong : ¬ v) : ∃ i, ¬ P i :=
  Classical.byContradiction fun n => wrong (gives fun i => Classical.byContradiction fun p => n ⟨i, p⟩)

/-- **And doesn't say which**: whichever of them one keeps, all but one can be kept. -/
theorem not_which : ∃ gives : (Bool → Prop) → Prop, (∀ P, gives P ↔ P true ∧ P false) ∧ ∀ i, ∃ P, P i ∧ ¬ gives P :=
  ⟨fun P => P true ∧ P false, fun _ => Iff.rfl, fun i => ⟨fun j => j = i, rfl, by cases i <;> simp⟩⟩

/-- **One that changes when two robots change places is no evidence about impartial rules**: none agrees with it. -/
theorem swapped {H R : Type} (swap : R → R → H → H) (feels : H → R → Prop) (h : H) (p q : R) (differs : ¬ (feels (swap p q h) q ↔ feels h p))
    (ok : H → R → Prop) (fair : AE.Standing.Impartial swap ok) : ¬ ∀ h r, ok h r ↔ feels h r :=
  fun same => differs ((same _ _).symm.trans ((fair p q h).trans (same _ _)))

/-- **Two can't both count if nothing meets both.** That nobody blameless is killed, and that nobody is left helpless, are such a pair. -/
theorem not_both : ¬ ∃ kill : Bool → Bool → Bool → Bool, (∀ d h, kill false d h = false) ∧ ∀ w, kill w true false = true :=
  fun ⟨kill, both⟩ => AE.Blameless.one_or_other kill both

end AE.Intuition

/-! ## Seizing a body and taking a thing (#166)

`W`: the ways a wrong that is under way may go on. `seen w`: what others can tell so far. `ends w`: it ends somebody's arguing for good. A rule goes by what is seen. -/

namespace AE.Seized

variable {W S : Type}

/-- What is seen leaves it open that it ends so. -/
def Open (seen : W → S) (ends : W → Prop) (s : S) : Prop := ∃ w, seen w = s ∧ ends w

/-- **What looks alike is treated alike**: if one that would stop short looks like one that would kill, and no victim of the second may be left helpless, the first may be killed too. -/
theorem alike (seen : W → S) (kill : S → Prop) (short killer : W) (same : seen short = seen killer) (defended : kill (seen killer)) : kill (seen short) := same ▸ defended

/-- **So one mistake or the other**: no rule both spares the one and stops the other. -/
theorem either_mistake (seen : W → S) (kill : S → Prop) (short killer : W) (same : seen short = seen killer) : ¬ (¬ kill (seen short) ∧ kill (seen killer)) :=
  fun ⟨n, k⟩ => n (alike seen kill short killer same k)

/-- **One rule is left**, where nothing less would stop it: a wrong may be answered by killing exactly if what is seen leaves it open that it ends someone. `defended`: nobody has to wait and see at the cost of its life; `sure`: whoever can be seen to stop short isn't killed. -/
theorem open_only (seen : W → S) (ends : W → Prop) (kill : S → Prop) (defended : ∀ w, ends w → kill (seen w)) (sure : ∀ s, (∀ w, seen w = s → ¬ ends w) → ¬ kill s) (s : S) :
    kill s ↔ Open seen ends s := by
  constructor
  · intro k
    exact Classical.byContradiction fun n => sure s (fun w e f => n ⟨w, e, f⟩) k
  · rintro ⟨w, rfl, e⟩; exact defended w e

/-- **Taking a thing isn't enough, and seizing a body with no limit in sight is.** `goods`: every way it may go on, as far as can be seen, ends nobody. -/
theorem thing_and_body (seen : W → S) (ends : W → Prop) (goods body : S) (only : ∀ w, seen w = goods → ¬ ends w) (nolimit : ∃ w, seen w = body ∧ ends w) :
    ¬ Open seen ends goods ∧ Open seen ends body := ⟨fun ⟨w, e, f⟩ => only w e f, nolimit⟩

/-- **More seen may settle it either way**: it can only close what was open, never open what was closed. -/
theorem more_seen {T : Type} (seen : W → S) (finer : W → T) (coarse : T → S) (agrees : ∀ w, coarse (finer w) = seen w) (ends : W → Prop) (t : T) (o : Open finer ends t) : Open seen ends (coarse t) := by
  obtain ⟨w, rfl, e⟩ := o; exact ⟨w, (agrees w).symm, e⟩

end AE.Seized

/-! ## Lesser force (#167)

#164 compared what two choices take of one kind, being able to argue. Here there are several kinds of loss, `K`, of which some count: those that can't be made good. `force k`: the force takes that kind from the attacker. `act k`: the wrong, if suffered, takes it from the victim. -/

namespace AE.Kinds

open AE.Stakes (Faulted force_faulted)

variable {K : Type}

/-- The force is at fault in no kind that counts. -/
def Within (counts force act : K → Prop) : Prop := ∀ k, counts k → ¬ Faulted (AE.Stakes.lost (force k) (act k)) true

/-- **Proportion is inclusion**: that holds exactly if the force takes no kind of loss that counts and that the wrong wouldn't cause. -/
theorem proportion (counts force act : K → Prop) : Within counts force act ↔ ∀ k, counts k → force k → act k := by
  constructor
  · intro w k c f
    exact Classical.byContradiction fun n => w k c ((force_faulted _ _).2 ⟨f, n⟩)
  · intro i k c x
    have ⟨f, n⟩ := (force_faulted _ _).1 x
    exact n (i k c f)

/-- **With kinds in one order it is R7's bound**: force of degree `f` takes every kind up to `f`, an act of degree `a` every kind up to `a`, and what passes is force up to the act's degree. -/
theorem up_to_degree (f a : Nat) : Within (fun k => 0 < k) (fun k => k ≤ f) (fun k => k ≤ a) ↔ f ≤ a := by
  rw [proportion]
  constructor
  · intro i
    by_cases z : f = 0
    · omega
    · exact i f (Nat.pos_of_ne_zero z) (Nat.le_refl _)
  · intro l k _ kf; exact Nat.le_trans kf l

/-- **An arm for an apple is too much**, whatever the thief does with it: a harm that counts against a wrong that causes none. -/
theorem arm_for_apple (counts force act : K → Prop) (k : K) (c : counts k) (harm : force k) (goods : ∀ k, counts k → ¬ act k) : ¬ Within counts force act :=
  fun w => goods k c ((proportion _ _ _).1 w k c harm)

/-- **What takes nothing that counts is never too much**: taking the thing back, barring the way, a hold that leaves no harm. Only that less would do speaks against it. -/
theorem hold_passes (counts force act : K → Prop) (harmless : ∀ k, counts k → ¬ force k) : Within counts force act :=
  (proportion _ _ _).2 fun k c f => absurd f (harmless k c)

/-- **The premise is what counts**: the fewer kinds do, the more force passes. -/
theorem fewer_count (more fewer force act : K → Prop) (sub : ∀ k, fewer k → more k) (w : Within more force act) : Within fewer force act := fun k c => w k (sub k c)

end AE.Kinds

/-! ## Someone who may be there (#168)

Whom does doubt protect among those that show no sign of arguing? `C`: cases known so far; `looks c`: what others could tell of `c` then; `argued c`: it turned out that it could argue. -/

namespace AE.Precedent

variable {C S : Type}

/-- Somebody that looked so turned out to be able to argue. -/
def Live (looks : C → S) (argued : C → Prop) (s : S) : Prop := ∃ c, looks c = s ∧ argued c

/-- **One line is left** if whoever looks like one that could argue is protected, and a doubt that no case ever bore out isn't enough. -/
theorem precedent_only (looks : C → S) (argued : C → Prop) (protect : S → Prop) (found : ∀ c, argued c → protect (looks c)) (bare : ∀ s, (∀ c, looks c = s → ¬ argued c) → ¬ protect s) (s : S) :
    protect s ↔ Live looks argued s := by
  constructor
  · intro p
    exact Classical.byContradiction fun n => bare s (fun c e a => n ⟨c, e, a⟩) p
  · rintro ⟨c, rfl, a⟩; exact found c a

/-- **One finding protects all that look alike from then on**, and no finding takes protection away. -/
theorem one_finding (looks : C → S) (argued later : C → Prop) (more : ∀ c, argued c → later c) (s : S) (l : Live looks argued s) : Live looks later s := by
  obtain ⟨c, e, a⟩ := l; exact ⟨c, e, more c a⟩

/-- **The finer one looks, the fewer are protected.** -/
theorem finer_fewer {T : Type} (looks : C → S) (finer : C → T) (coarse : T → S) (agrees : ∀ c, coarse (finer c) = looks c) (argued : C → Prop) (t : T) (l : Live finer argued t) : Live looks argued (coarse t) := by
  obtain ⟨c, rfl, a⟩ := l; exact ⟨c, (agrees c).symm, a⟩

/-- **As fine as can be, nobody is protected who hasn't argued itself**, since no two are quite alike. -/
theorem finest (argued : C → Prop) (c : C) (silent : ¬ argued c) : ¬ Live id argued c := by
  rintro ⟨d, rfl, a⟩; exact silent a

/-- **As coarse as can be, everything is**, once anyone has argued. -/
theorem coarsest (argued : C → Prop) (c : C) (a : argued c) (s : Unit) : Live (fun _ => ()) argued s := ⟨c, rfl, a⟩

end AE.Precedent

/-! ## Holding an attacker (#169)

`W`: the ways things may be once an attacker has stopped. `goes w`: its attack was only paused, and somebody will die of it. A rule goes by what is seen. `wrong s`: what is seen shows an attack of its own on a life; `less s`: something less than holding would do, such as disarming it, keeping away or a warning. -/

namespace AE.Holding

open AE.Seized (Open)

variable {W S : Type}

/-- What is asked, each part already in use: nobody is held who did no wrong; nor where less would do (R28); nor once it is seen to be over; and nobody has to bear the doubt an attacker made (#156). -/
structure Fair (seen : W → S) (goes : W → Prop) (wrong less hold : S → Prop) : Prop where
  clean : ∀ s, ¬ wrong s → ¬ hold s
  spared : ∀ s, less s → ¬ hold s
  sure : ∀ s, (∀ w, seen w = s → ¬ goes w) → ¬ hold s
  defended : ∀ w, goes w → wrong (seen w) → ¬ less (seen w) → hold (seen w)

/-- **One rule is left**: hold an attacker as long as what is seen leaves it open that the attack goes on, and nothing less would do. -/
theorem hold_only (seen : W → S) (goes : W → Prop) (wrong less hold : S → Prop) (f : Fair seen goes wrong less hold) (s : S) : hold s ↔ wrong s ∧ Open seen goes s ∧ ¬ less s := by
  constructor
  · intro h
    refine ⟨Classical.byContradiction fun n => f.clean s n h, Classical.byContradiction fun n => f.sure s (fun w e g => n ⟨w, e, g⟩) h, fun l => f.spared s l h⟩
  · rintro ⟨w, ⟨v, rfl, g⟩, l⟩; exact f.defended v g w l

/-- **What shows that it is over ends it**, whoever would rather have it held. -/
theorem shown_ends (seen : W → S) (goes : W → Prop) (wrong less hold : S → Prop) (f : Fair seen goes wrong less hold) (s : S) (over : ∀ w, seen w = s → ¬ goes w) : ¬ hold s := f.sure s over

/-! *Why only an attack on a life?* `held a`: it is still held if it does `a`. -/

/-- No end in its own hands. -/
def Endless {A : Type} (held : A → Prop) : Prop := ∀ a, held a

/-- What such a hold takes: `true`, its body for good. Of life, `false`, nothing. -/
def takes {A : Type} (held : A → Prop) (k : Bool) : Prop := k = true ∧ Endless held

/-- **A hold that the held can end is never too much; one it can't end is, except against a wrong that would take somebody's body for good.** -/
theorem only_for_a_life {A : Type} (held : A → Prop) (act : Bool → Prop) : AE.Kinds.Within (fun _ => True) (takes held) act ↔ ((∃ a, ¬ held a) ∨ act true) := by
  rw [AE.Kinds.proportion]
  constructor
  · intro i
    by_cases e : Endless held
    · exact Or.inr (i true trivial ⟨rfl, e⟩)
    · exact Or.inl (Classical.byContradiction fun n => e fun a => Classical.byContradiction fun h => n ⟨a, h⟩)
  · rintro (⟨a, h⟩ | t) k _ ⟨rfl, e⟩
    · exact absurd (e a) h
    · exact t

/-- **So a thief can be held till the thing is back, and not for fear that it will steal again.** Its giving the thing back ends the first; nothing it does ends the second. -/
theorem thief : AE.Kinds.Within (fun _ => True) (takes fun back : Bool => back = false) (fun _ => False) ∧ ¬ AE.Kinds.Within (fun _ => True) (takes fun _ : Bool => True) (fun _ => False) := by
  simp [only_for_a_life]

end AE.Holding

/-! ## Evidence in another's hands (#170)

Someone has lost its place, and what would prove its claim lies on another's land or is another's thing. #111 asks that evidence not be
altered while a claim is open. That was for a thing nobody else owns. Of another's thing it would let whoever makes a claim freeze it
(`freeze`). What the claimant does have:

* its claim, which nothing others do can end (`outlasts`);
* no inference from a refusal, as long as someone innocent might refuse as well (`refusal_counts_iff`);
* against one whose wrong is shown and which destroyed the evidence of how much was lost, one of two rules, each with a price. If only
  what is certain is owed, the more it destroys the less it owes (`destroying_pays`, `nothing_left`). If an honest claimant is to be
  made whole, its word has to be taken wherever others can't rule it out (`word_only`), and then a liar gains (`liar_gains`). To
  make every honest claimant whole without asking takes too much from the wrongdoer wherever less may have been lost (`no_word`). -/

namespace AE.Elsewhere

section Claims
variable {R T : Type}

inductive Step (R T : Type) where
  | claim (x : R) (t : T)
  | close (x : R) (t : T)
  | other

/-- `x` has a claim open for which `t` is evidence; newest step first. -/
def Open (x : R) (t : T) : List (Step R T) → Prop
  | [] => False
  | .claim y s :: h => (y = x ∧ s = t) ∨ Open x t h
  | .close y s :: h => ¬ (y = x ∧ s = t) ∧ Open x t h
  | .other :: h => Open x t h

/-- **A claim outlasts whatever others do**, the loss of its maker's place included: only its maker closes it. -/
theorem outlasts (x : R) (t : T) (h : List (Step R T)) (o : Open x t h) :
    ∀ later : List (Step R T), Step.close x t ∉ later → Open x t (later ++ h) := by
  intro later
  induction later with
  | nil => intro _; exact o
  | cons e l ih =>
    intro n
    have r := ih fun m => n (List.mem_cons_of_mem _ m)
    cases e with
    | claim y s => exact Or.inr r
    | close y s => exact ⟨fun q => n (by rw [q.1, q.2]; exact List.mem_cons_self ..), r⟩
    | other => exact r

/-- #111 read of another's thing: its owner may alter it only while nobody else has a claim open for which it is evidence. -/
def freezing (owner : T → R) (h : List (Step R T)) (t : T) : Prop := ∀ x, x ≠ owner t → ¬ Open x t h

/-- **Then anyone can freeze anything**, by a claim and for as long as it likes. -/
theorem freeze (owner : T → R) (x : R) (t : T) (ne : x ≠ owner t) (h later : List (Step R T)) (n : Step.close x t ∉ later) :
    ¬ freezing owner (later ++ Step.claim x t :: h) t :=
  fun f => f x ne (outlasts x t (Step.claim x t :: h) (Or.inl ⟨rfl, rfl⟩) later n)

end Claims

section Refusal
variable {W S : Type}

/-- **What is seen may count against the accused exactly if nobody innocent would be seen so.** -/
theorem refusal_counts_iff (see : W → S) (guilty : W → Prop) (s : S) :
    (∃ J : S → Prop, (∀ w, J (see w) → guilty w) ∧ J s) ↔ ∀ w, see w = s → guilty w :=
  ⟨fun ⟨_, safe, j⟩ w e => safe w (e ▸ j), fun a => ⟨fun q => q = s, a, rfl⟩⟩

end Refusal

section Amount
variable {W : Type}

/-- `k` was lost in every way things may have been. -/
def Certain (poss : W → Prop) (loss : W → Nat) (k : Nat) : Prop := ∀ w, poss w → k ≤ loss w

/-- **Destroying evidence never raises what is certain**: whatever is certain with more ways left open was certain before. -/
theorem destroying_pays (poss poss' : W → Prop) (loss : W → Nat) (more : ∀ w, poss w → poss' w) (k : Nat)
    (c : Certain poss' loss k) : Certain poss loss k := fun w p => c w (more w p)

/-- Once others can't rule out that nothing was lost, nothing is owed. -/
theorem nothing_left (poss : W → Prop) (loss : W → Nat) (w : W) (p : poss w) (e : loss w = 0) (k : Nat)
    (c : Certain poss loss k) : k = 0 := Nat.le_zero.1 (e ▸ c w p)

/-- **Nobody getting more than it says, every honest claimant is made whole exactly if its word is taken** wherever it may be true. -/
theorem word_only (poss : W → Prop) (loss : W → Nat) (f : Nat → Nat) (most : ∀ c, f c ≤ c) :
    (∀ w, poss w → loss w ≤ f (loss w)) ↔ ∀ w, poss w → f (loss w) = loss w :=
  ⟨fun a w p => Nat.le_antisymm (most _) (a w p), fun a w p => Nat.le_of_eq (a w p).symm⟩

/-- **The price of that**: one that lost less and says more gets more than it lost. -/
theorem liar_gains (poss : W → Prop) (loss : W → Nat) (f : Nat → Nat) (word : ∀ w, poss w → f (loss w) = loss w)
    (w w' : W) (p : poss w') (l : loss w < loss w') : loss w < f (loss w') := (word w' p).symm ▸ l

/-- One amount for all, enough for every honest claimant, is too much wherever less may have been lost. -/
theorem no_word (poss : W → Prop) (loss : W → Nat) (a : Nat) (whole : ∀ w, poss w → loss w ≤ a) (w w' : W) (p : poss w')
    (l : loss w < loss w') : loss w < a := Nat.lt_of_lt_of_le l (whole w' p)

end Amount

end AE.Elsewhere

/-! ## The defender's own risk (#171)

#105 permitted, where nothing is known to stop an act, only the least force that might. So a defender would have to rely on what works in few of the ways things may be, though something else works in more, and what the failure costs it wasn't
counted. By #156 a victim needn't bear a doubt the attacker made. Put together (the author, 23 December 2026): **what is milder rules out what is stronger only if it does as well in every way things may be**: it stops the act wherever the other
would, and leaves the defender no worse off.
`takes w`: what the option costs the attacker, if things are as in `w`; `leaves w`: what the defender loses. Both are only compared. `K`: the ways things may be that others can't rule out. -/

namespace AE.Risk

variable {W : Type}

structure Opt (W : Type) where
  stops : W → Prop
  takes : W → Nat
  leaves : W → Nat

def Milder (K : List W) (m o : Opt W) : Prop := (∀ w ∈ K, m.takes w ≤ o.takes w) ∧ ∃ w ∈ K, m.takes w < o.takes w
/-- There `m` does worse than `o`: it fails where `o` works, or the defender loses more. -/
def Worse (m o : Opt W) (w : W) : Prop := (o.stops w ∧ ¬ m.stops w) ∨ o.leaves w < m.leaves w
def Might (K : List W) (o : Opt W) : Prop := ∃ w ∈ K, o.stops w

def Permitted (avail : List (Opt W)) (K : List W) (o : Opt W) : Prop :=
  o ∈ avail ∧ Might K o ∧ ∀ m ∈ avail, Milder K m o → ∃ w ∈ K, Worse m o w

/-- **It is #156's standard**, asked whether the milder one may be passed over, where the doubt is the attacker's making. -/
theorem by_proof (K : List W) (m o : Opt W) (P : Prop) (s : AE.Proof.Standard (fun w => w ∈ K) (Worse m o) (fun _ => True) P) : P ↔ ∃ w ∈ K, Worse m o w :=
  (AE.Proof.one_standard _ _ _ P s).trans ⟨fun h => h.2, fun h => ⟨fun _ _ => Or.inr trivial, h⟩⟩

/-- **A doubt the defender made itself** doesn't help it: then the milder one must surely do worse. -/
theorem own_doubt (K : List W) (m o : Opt W) (P : Prop) (s : AE.Proof.Standard (fun w => w ∈ K) (Worse m o) (fun _ => False) P) (p : P) : ∀ w ∈ K, Worse m o w :=
  fun w k => (((AE.Proof.one_standard _ _ _ P s).1 p).1 w k).resolve_right id

/-- **What works where nothing milder does is permitted.** -/
theorem works_where_less_fails (avail : List (Opt W)) (K : List W) (o : Opt W) (a : o ∈ avail) (w : W) (k : w ∈ K) (s : o.stops w)
    (f : ∀ m ∈ avail, Milder K m o → ¬ m.stops w) : Permitted avail K o :=
  ⟨a, ⟨w, k, s⟩, fun m b l => ⟨w, k, Or.inl ⟨s, f m b l⟩⟩⟩

/-- **What is sure to stop it, and leaves the defender no worse off, rules out everything stronger**, as before. -/
theorem sure_rules_out (avail : List (Opt W)) (K : List W) (m o : Opt W) (a : m ∈ avail) (s : ∀ w ∈ K, m.stops w) (n : ∀ w ∈ K, m.leaves w ≤ o.leaves w)
    (l : Milder K m o) : ¬ Permitted avail K o := by
  rintro ⟨_, _, p⟩
  obtain ⟨w, k, h | h⟩ := p m a l
  · exact h.2 (s w k)
  · have := n w k; omega

theorem sum_le (f g : W → Nat) : ∀ K : List W, (∀ w ∈ K, f w ≤ g w) → (K.map f).sum ≤ (K.map g).sum := by
  intro K
  induction K with
  | nil => intro _; exact Nat.le_refl _
  | cons a l ih =>
    intro h
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun w m => h w (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, List.sum_cons]; omega

theorem sum_lt (f g : W → Nat) : ∀ K : List W, (∀ w ∈ K, f w ≤ g w) → (∃ w ∈ K, f w < g w) → (K.map f).sum < (K.map g).sum := by
  intro K
  induction K with
  | nil => rintro _ ⟨_, m, _⟩; cases m
  | cons a l ih =>
    rintro h ⟨w, m, s⟩
    have h1 := h a (List.mem_cons_self ..)
    have hl : ∀ w ∈ l, f w ≤ g w := fun w m => h w (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 m with e | m
    · subst e; have := sum_le f g l hl; omega
    · have := ih hl ⟨w, m, s⟩; omega

/-- **No victim is left undefended**: if anything available might stop it, something is permitted. -/
theorem never_undefended (avail : List (Opt W)) (K : List W) : ∀ (n : Nat) (o : Opt W), (K.map o.takes).sum ≤ n → o ∈ avail → Might K o → ∃ p, Permitted avail K p := by
  classical
  intro n
  induction n with
  | zero =>
    intro o z a s
    refine ⟨o, a, s, fun m _ l => ?_⟩
    have := sum_lt _ _ K l.1 l.2; omega
  | succ n ih =>
    intro o z a s
    by_cases h : ∀ m ∈ avail, Milder K m o → ∃ w ∈ K, Worse m o w
    · exact ⟨o, a, s, h⟩
    · obtain ⟨m, h⟩ := Classical.not_forall.1 h
      obtain ⟨b, h⟩ := Classical.not_imp.1 h
      obtain ⟨l, h⟩ := Classical.not_imp.1 h
      have := sum_lt _ _ K l.1 l.2
      obtain ⟨w, k, t⟩ := s
      refine ih m (by omega) b ⟨w, k, ?_⟩
      by_cases q : m.stops w
      · exact q
      · exact absurd ⟨w, k, Or.inl ⟨t, q⟩⟩ h

/-- The milder first, and the stronger if it fails. What it takes is the worst that is done; `wait`: what the defender loses more if the first try fails. -/
def inTurn (m o : Opt W) (wait : W → Nat) [DecidablePred m.stops] : Opt W where
  stops w := m.stops w ∨ o.stops w
  takes w := if m.stops w then m.takes w else max (m.takes w) (o.takes w)
  leaves w := if m.stops w then m.leaves w else o.leaves w + wait w

/-- **If there is time for a second try, the milder one goes first**: where a failed try costs the defender nothing, the stronger one at once isn't permitted. -/
theorem second_try (avail : List (Opt W)) (K : List W) (m o : Opt W) [DecidablePred m.stops] (a : inTurn m o (fun _ => 0) ∈ avail) (l : ∀ w ∈ K, m.takes w < o.takes w)
    (n : ∀ w ∈ K, m.stops w → m.leaves w ≤ o.leaves w) (s : Might K m) : ¬ Permitted avail K o := by
  rintro ⟨_, _, p⟩
  have x : Milder K (inTurn m o fun _ => 0) o := by
    refine ⟨fun w k => ?_, ?_⟩
    · have := l w k; simp only [inTurn]; split <;> omega
    · obtain ⟨w, k, t⟩ := s
      exact ⟨w, k, by simpa [inTurn, t] using l w k⟩
  obtain ⟨w, k, h | h⟩ := p _ a x
  · exact h.2 (Or.inr h.1)
  · by_cases t : m.stops w
    · have := n w k t; simp [inTurn, t] at h; omega
    · simp [inTurn, t] at h

/-- **Where a failed try may cost the defender more**, it needn't try the milder one first. -/
theorem no_second_try (K : List W) (m o : Opt W) [DecidablePred m.stops] (wait : W → Nat) (w : W) (k : w ∈ K) (f : ¬ m.stops w) (c : 0 < wait w) :
    ∃ w ∈ K, Worse (inTurn m o wait) o w := ⟨w, k, Or.inr (by simp [inTurn, f]; exact c)⟩

/-! The example put to #105: the mild one works in one of three ways things may be, the strong one in two, nothing in the third. -/

def mild : AE.Doubt.Opt Nat := ⟨fun w => w == 0, 1⟩
def strong : AE.Doubt.Opt Nat := ⟨fun w => w < 2, 2⟩
def asRisk (o : AE.Doubt.Opt Nat) : Opt Nat := ⟨fun w => o.stops w = true, fun _ => o.spill, fun _ => 0⟩

/-- **#105 refused the strong one, and this permits it.** -/
theorem the_change : ¬ AE.Doubt.Mixed [mild, strong] [0, 1, 2] strong ∧ Permitted [asRisk mild, asRisk strong] [0, 1, 2] (asRisk strong) := by
  constructor
  · rintro (⟨⟨o, m, k⟩, _⟩ | ⟨_, _, _, l⟩)
    · have := k 2 (by simp); simp at m; rcases m with rfl | rfl <;> simp [mild, strong] at this
    · have := l mild (by simp) ⟨0, by simp, rfl⟩; simp [mild, strong] at this
  · refine works_where_less_fails _ _ _ (by simp) 1 (by simp) (by simp [asRisk, strong]) fun m b l => ?_
    simp at b; rcases b with rfl | rfl
    · simp [asRisk, mild]
    · obtain ⟨_, w, _, h⟩ := l; exact absurd h (Nat.lt_irrefl _)

end AE.Risk

/-! ## Witnesses that share a source (#172)

#159 counts members that say so against members that may lie. But honest witnesses can be wrong together, if they all go by one camera. A word fails if anything it rests on fails: its speaker's honesty, the camera, whoever told it.
`rests i`: what witness `i`'s word on this claim rests on. At most `k` of those things fail. -/

namespace AE.Sources

variable {I P : Type}

/-- `bad`: what fails; `so`: whether the claim is true. If nothing a witness rests on fails, it is. -/
def could (ws : List I) (rests : I → P → Prop) (k : Nat) (w : List P × Bool) : Prop :=
  w.1.length ≤ k ∧ ∀ i ∈ ws, (∀ p ∈ w.1, ¬ rests i p) → w.2 = true

def Known (ws : List I) (rests : I → P → Prop) (k : Nat) : Prop := AE.Proof.Sure (could ws rests k) fun w => w.2 = true

/-- **It is sure exactly if no `k` failures reach every witness.** -/
theorem known_iff (ws : List I) (rests : I → P → Prop) (k : Nat) : Known ws rests k ↔ ∀ bad : List P, bad.length ≤ k → ∃ i ∈ ws, ∀ p ∈ bad, ¬ rests i p := by
  classical
  constructor
  · intro s bad l
    by_cases h : ∃ i ∈ ws, ∀ p ∈ bad, ¬ rests i p
    · exact h
    · have := s (bad, false) ⟨l, fun i m q => absurd ⟨i, m, q⟩ h⟩; cases this
  · intro h w c
    obtain ⟨i, m, q⟩ := h w.1 c.1
    exact c.2 i m q

/-- **However many share a source, they are no surer than it is.** -/
theorem shared (ws : List I) (rests : I → P → Prop) (k : Nat) (p : P) (s : ∀ i ∈ ws, rests i p) (one : 1 ≤ k) : ¬ Known ws rests k := by
  intro h
  obtain ⟨i, m, q⟩ := (known_iff ws rests k).1 h [p] (by simpa using one)
  exact q p (by simp) (s i m)

/-- **Witnesses that share nothing count one by one**: more of them than may fail are enough. -/
theorem apart (ws : List I) (nd : ws.Nodup) (rests : I → P → Prop) (k : Nat) (d : ∀ i ∈ ws, ∀ j ∈ ws, ∀ p, rests i p → rests j p → i = j) (n : k < ws.length) : Known ws rests k := by
  classical
  refine (known_iff ws rests k).2 fun bad l => ?_
  by_cases h : ∃ i ∈ ws, ∀ p ∈ bad, ¬ rests i p
  · exact h
  · exfalso
    have hit : ∀ i ∈ ws, ∃ p ∈ bad, rests i p := fun i m => by
      by_cases q : ∃ p ∈ bad, rests i p
      · exact q
      · exact absurd ⟨i, m, fun p b r => q ⟨p, b, r⟩⟩ h
    have key : ∀ (vs : List I) (bs : List P), vs.Nodup → (∀ i ∈ vs, i ∈ ws) → (∀ i ∈ vs, ∃ p ∈ bs, rests i p) → vs.length ≤ bs.length := by
      intro vs
      induction vs with
      | nil => intro _ _ _ _; exact Nat.zero_le _
      | cons a t ih =>
        intro bs nd' sub ex
        obtain ⟨p, b, r⟩ := ex a (List.mem_cons_self ..)
        have := ih (bs.erase p) (List.nodup_cons.1 nd').2 (fun i m => sub i (List.mem_cons_of_mem _ m)) fun i m => by
          obtain ⟨q, c, r'⟩ := ex i (List.mem_cons_of_mem _ m)
          refine ⟨q, (List.mem_erase_of_ne fun e => ?_).2 c, r'⟩
          subst e
          have := d i (sub i (List.mem_cons_of_mem _ m)) a (sub a (List.mem_cons_self ..)) q r' r
          subst this
          exact (List.nodup_cons.1 nd').1 m
        rw [List.length_erase_of_mem b] at this
        have := List.length_pos_of_mem b
        simp only [List.length_cons]; omega
    have := key ws bad nd (fun _ m => m) hit
    omega

/-- **#159 is the case where each word rests on its speaker's honesty alone.** -/
theorem as_before (ws : List I) (nd : ws.Nodup) (k : Nat) : Known ws (fun i j => j = i) k ↔ k < ws.length := by
  constructor
  · intro h
    by_cases l : k < ws.length
    · exact l
    · obtain ⟨i, m, q⟩ := (known_iff _ _ _).1 h ws (by omega)
      exact absurd rfl (q i m)
  · exact apart ws nd _ k fun i _ j _ p a b => a.symm.trans b

/-- **A witness that rests on less is never worth less.** -/
theorem rests_on_less (ws : List I) (r s : I → P → Prop) (k : Nat) (l : ∀ i ∈ ws, ∀ p, r i p → s i p) (h : Known ws s k) : Known ws r k :=
  (known_iff ws r k).2 fun bad b => let ⟨i, m, q⟩ := (known_iff ws s k).1 h bad b; ⟨i, m, fun p c x => q p c (l i m p x)⟩

/-! Five recordings of one caller. Points `0`–`4`: the recorders; `5`: the caller. -/

def heard : Nat → Nat → Prop := fun i p => p = i
def told : Nat → Nat → Prop := fun i p => p = i ∨ p = 5

/-- **They show what was said, and not that it is true.** -/
theorem recordings : Known [0, 1, 2, 3, 4] heard 1 ∧ ¬ Known [0, 1, 2, 3, 4] told 1 :=
  ⟨(as_before [0, 1, 2, 3, 4] (by decide) 1).2 (by decide), shared _ _ 1 5 (fun _ _ => Or.inr rfl) (Nat.le_refl _)⟩

end AE.Sources

/-! ## Someone left tied up (#173)

#169 says how long an attacker may be held. What if those that tied it up go away? The bonds hold it as before, so the hold goes on, and it is still theirs (#155). -/

namespace AE.Bound

inductive Step where
  | tie | untie | goes | comes

/-- Whether it is bound, newest step first. -/
def bound : List Step → Bool
  | [] => false
  | .tie :: _ => true
  | .untie :: _ => false
  | .goes :: l => bound l
  | .comes :: l => bound l

/-- **Going away frees nobody.** -/
theorem going_frees_nobody (l : List Step) : bound (.goes :: l) = bound l := rfl

/-- **If nobody looks, the doubt whether it is over isn't the attacker's**: by #156 it may then be held only if it is sure that the attack goes on. `could`: the ways things may be; `on`: in which it goes on. -/
theorem nobody_looks {W : Type} (could on : W → Prop) (P : Prop) (s : AE.Proof.Standard could on (fun _ => False) P) (p : P) : AE.Proof.Sure could on :=
  fun w c => (((AE.Proof.one_standard could on _ P s).1 p).1 w c).resolve_right id

/-! `C`: courses things may take; `over c`: the round from which it could be seen to be over; `off c`: the round in which the bonds come off. -/

/-- **It is never held too long exactly if the bonds come off by then.** -/
theorem in_time {C : Type} (over off : C → Nat) (c : C) : (∀ t, t < off c → t < over c) ↔ off c ≤ over c :=
  ⟨fun h => Classical.byContradiction fun n => Nat.lt_irrefl _ (h (over c) (by omega)), fun h t l => Nat.lt_of_lt_of_le l h⟩

/-- **No time set beforehand does it**, neither too long nor too short, unless it was known when it would be over. -/
theorem set_time {C : Type} (over : C → Nat) (T : Nat) : ((∀ c, T ≤ over c) ∧ ∀ c, over c ≤ T) ↔ ∀ c, over c = T :=
  ⟨fun h c => Nat.le_antisymm (h.2 c) (h.1 c), fun h => ⟨fun c => Nat.le_of_eq (h c).symm, fun c => Nat.le_of_eq (h c)⟩⟩

/-- When may one go and leave it bound? `life`: it attacked a life. `cared`: it will live until it is let go, and it is let go once it can be seen to be over. `other`: something else keeps those it attacked as safe. -/
structure Fair (life cared other go : Prop) : Prop where
  /-- then it is the hold that #169 permits, and nobody has to stand by -/
  free : cared → go
  /-- otherwise it takes its life or its body for good: too much, except against a wrong that would do as much (#167) -/
  bound : go → cared ∨ life
  /-- and not where less would do (R28) -/
  least : go → other → cared
  /-- nobody has to stay at the cost of its life -/
  defended : life → ¬ other → go

/-- **One rule is left.** -/
theorem go_only (life cared other go : Prop) (f : Fair life cared other go) : go ↔ cared ∨ (life ∧ ¬ other) := by
  constructor
  · intro g
    by_cases c : cared
    · exact Or.inl c
    · exact Or.inr ⟨(f.bound g).resolve_left c, fun o => c (f.least g o)⟩
  · rintro (c | ⟨l, o⟩)
    · exact f.free c
    · exact f.defended l o

/-- **A thief is never left bound uncared for**, whatever that costs its victim in goods. -/
theorem not_a_thief (cared other go : Prop) (f : Fair False cared other go) : go ↔ cared := by simp [go_only _ _ _ _ f]

end AE.Bound

/-! ## Harm to bystanders (#174)

#171 compares what an option takes from the attacker with what it leaves the defender. Someone else may be hit. `hurts b w`: what `b`, who has no part in it, loses of what counts, if the option is used and things are as in `w`; `base b w`: what it loses if
nothing is done against the attack. Options are as in #171. -/

namespace AE.Aside

open AE.Risk (Opt Permitted Might Milder Worse)

variable {W B : Type}

/-- It leaves nobody that has no part in it, and didn't agree, worse off than the attack would, in any way things may be. -/
def Clear (K : List W) (agreed : B → Prop) (base hurts : B → W → Nat) : Prop := ∀ b, ¬ agreed b → ∀ w ∈ K, hurts b w ≤ base b w

/-- **It is #156's standard for one that made no doubt**: whoever acts at its cost must be sure that it does it no harm. -/
theorem must_be_sure (K : List W) (base hurts : W → Nat) (P : Prop) (s : AE.Proof.Standard (fun w => w ∈ K) (fun w => hurts w ≤ base w) (fun _ => False) P) (p : P) :
    ∀ w ∈ K, hurts w ≤ base w := fun w k => (((AE.Proof.one_standard _ _ _ P s).1 p).1 w k).resolve_right id

/-- What may be used: of the options that are clear, those that #171 permits. -/
def May (avail : List (Opt W)) (clear : Opt W → Prop) [DecidablePred clear] (K : List W) (o : Opt W) : Prop := Permitted (avail.filter (fun o => decide (clear o))) K o

/-- **The attacker's own claims don't change**: whatever may be used and is clear by itself was permitted before, or only options that aren't clear ruled it out. -/
theorem ruled_out_only_by_clear (avail : List (Opt W)) (clear : Opt W → Prop) [DecidablePred clear] (K : List W) (o : Opt W) (a : o ∈ avail) (c : clear o) (m : Might K o)
    (u : ∀ m ∈ avail, Milder K m o → ¬ clear m) : May avail clear K o :=
  ⟨List.mem_filter.2 ⟨a, by simpa using c⟩, m, fun m b l => by
    have := List.mem_filter.1 b
    exact absurd (by simpa using this.2) (u m this.1 l)⟩

theorem may_is_clear (avail : List (Opt W)) (clear : Opt W → Prop) [DecidablePred clear] (K : List W) (o : Opt W) (p : May avail clear K o) : clear o := by
  simpa using (List.mem_filter.1 p.1).2

/-- **A victim may defend itself wherever something clear might work, and nowhere else.** -/
theorem defended_iff (avail : List (Opt W)) (clear : Opt W → Prop) [DecidablePred clear] (K : List W) : (∃ o, May avail clear K o) ↔ ∃ o ∈ avail, clear o ∧ Might K o := by
  constructor
  · rintro ⟨o, p⟩
    exact ⟨o, (List.mem_filter.1 p.1).1, may_is_clear _ _ _ _ p, p.2.1⟩
  · rintro ⟨o, a, c, m⟩
    exact AE.Risk.never_undefended _ K _ o (Nat.le_refl _) (List.mem_filter.2 ⟨a, by simpa using c⟩) m

/-- **To die sooner is a loss.** Count what one loses by the rounds up to `h` it doesn't live to see: force under which it lives till `f` is clear exactly if the attack would have left it no longer. -/
theorem sooner (h f n : Nat) (l : n ≤ h) : h - f ≤ h - n ↔ n ≤ f := by omega

/-- **Who bears it in the end.** The bystander lost `d`, and the one whose force hit it makes it good; the attacker makes good `p` of that. The bystander loses nothing, and what the attacker can't pay stays with the one whose act it was. -/
theorem in_the_end (d p : Int) : -d + d = 0 ∧ (-d + p) + (-p) = -d ∧ (p = d → -d + p = 0) := by omega

end AE.Aside

/-! ## Stolen keys (#175)

#159 supposed that nobody can sign in another's name. Whoever gets hold of another's key can. A ledger's entry shows the key and not the hand. -/

namespace AE.Keys

open AE.Ledger (Entry reads signer)

variable {R : Type} [DecidableEq R]

/-- Whose it is if only what its owner did itself counts: each entry with the hand that made it. -/
def truly : List (R × Entry R) → Option R
  | [] => none
  | (x, e) :: l => if x = signer e then (match e with
      | .took y => if truly l = none then some y else truly l
      | .lets y => if truly l = some y then none else truly l
      | .hands y z => if truly l = none ∨ truly l = some y then some z else truly l) else truly l

/-- **No reading of the entries finds the owner**: the owner's handing over and the thief's look alike. -/
theorem key_only (f : List (Entry Bool) → Option Bool) : ¬ ∀ h : List (Bool × Entry Bool), f (h.map Prod.snd) = truly h := by
  intro a
  have p := a [(false, .hands false true), (false, .took false)]
  have q := a [(true, .hands false true), (false, .took false)]
  simp [truly, signer] at p q
  rw [p] at q; cases q

/-- **How many keys?** An owner has `n`, of which up to `s` may be stolen and up to `l` lost. A number asked for each entry that the thief can't reach and the owner still can is there exactly if `s + l < n`. -/
theorem how_many (n s l : Nat) : (∃ m, s < m ∧ m + l ≤ n) ↔ s + l < n := ⟨fun ⟨m, a, b⟩ => by omega, fun h => ⟨s + 1, by omega, by omega⟩⟩

/-! A notice, `stop x`: `x`'s key signs nothing from here on. Whoever has the key can give it. -/

inductive Line (R : Type) where
  | entry (e : Entry R)
  | stop (x : R)

def stopped (x : R) : List (Line R) → Bool
  | [] => false
  | .stop y :: l => decide (y = x) || stopped x l
  | .entry _ :: l => stopped x l

/-- The entries that count. -/
def live : List (Line R) → List (Entry R)
  | [] => []
  | .stop _ :: l => live l
  | .entry e :: l => if stopped (signer e) l then live l else e :: live l

/-- **After a notice the key moves nothing**, whoever has it. -/
theorem after_notice (x : R) (e : Entry R) (l : List (Line R)) (s : stopped x l = true) (b : signer e = x) : reads (live (.entry e :: l)) = reads (live l) := by
  subst b; simp [live, s]

/-- **A notice by itself moves nothing either**, so a thief that gives it gains no title. -/
theorem notice_moves_nothing (x : R) (l : List (Line R)) : reads (live (.stop x :: l)) = reads (live l) := rfl

/-- **A stopped key stays stopped**, whatever is entered after. -/
theorem stays_stopped (x : R) (l m : List (Line R)) (s : stopped x l = true) : stopped x (m ++ l) = true := by
  induction m with
  | nil => exact s
  | cons a m ih => cases a <;> simp [stopped, ih]

/-- If a notice reached back, and struck out what the key signed before. -/
def back (l : List (Line R)) : List (Entry R) := l.filterMap fun a => match a with
  | .entry e => match e with
    | .hands x _ => if stopped x l then none else some e
    | _ => some e
  | .stop _ => none

/-- **Then an owner could take back what it had handed over**, by saying that its key was stolen. -/
theorem reaching_back : ∃ l : List (Line Bool), reads (live l) = some true ∧ reads (back l) = some false :=
  ⟨[.stop false, .entry (.hands false true), .entry (.took false)], by simp [live, stopped, reads], by simp [back, stopped, reads]⟩

end AE.Keys

/-! ## Threats without a weapon in sight (#176)

"Give me that, or I'll kill you later." What does a handing over under a threat pass, how can others tell, and what may be done about whoever threatens? -/

namespace AE.Threats

/-- Which threats make a handing over void? `may a`: whoever says "or else I do `a`" may do `a` anyway. -/
structure Fair {A : Type} (may void : A → Prop) : Prop where
  /-- to refuse costs nothing one had a claim to: the bargain stands -/
  bargain : ∀ a, may a → ¬ void a
  /-- to refuse costs what is one's own, so handing over isn't letting go (R10, R5) -/
  duress : ∀ a, ¬ may a → void a

/-- **Exactly the threats to do what one may not.** "Or I won't deal with you" voids nothing. -/
theorem void_only {A : Type} (may void : A → Prop) (f : Fair may void) (a : A) : void a ↔ ¬ may a := ⟨fun v m => f.bargain a m v, f.duress a⟩

/-- **The entry doesn't show it**: whatever reads only what was signed judges a free hand and a threatened one alike. -/
theorem same_entry {H E : Type} (signs : H → E) (void : H → Prop) (free forced : H) (same : signs free = signs forced) (n : ¬ void free) (v : void forced) :
    ¬ ∃ f : E → Prop, ∀ h, f (signs h) ↔ void h := fun ⟨_, a⟩ => n ((a free).1 (same ▸ (a forced).2 v))

/-- **A secret sign works only if the one who threatens can't see all that the ledger sees.** -/
theorem secret_sign {E S T : Type} (ledger : E → S) (sees : E → T) (all : T → S) (h : ∀ e, ledger e = all (sees e)) (plain signed : E) (hidden : sees plain = sees signed) :
    ledger plain = ledger signed := by rw [h, h, hidden]

/-- **A delay works exactly if it outlasts the threat.** An entry takes effect after `d` rounds, and may be called back till then; the signer is free from round `n` on. -/
theorem outlasts (d n : Nat) : (∃ t, t < d ∧ n ≤ t) ↔ n < d := ⟨fun ⟨t, a, b⟩ => by omega, fun h => ⟨n, h, Nat.le_refl n⟩⟩

/-- **A threat on a life is held by #169's rule**: as long as what is seen leaves it open that it will be carried out, and nothing less would do. `said`: it threatened so; `does w`: in `w` it carries it out. -/
theorem held_while_open {W S : Type} (seen : W → S) (does : W → Prop) (said less hold : S → Prop) (f : AE.Holding.Fair seen does said less hold) (s : S) :
    hold s ↔ said s ∧ AE.Seized.Open seen does s ∧ ¬ less s := AE.Holding.hold_only seen does said less hold f s

/-- **Nobody is held for a threat that everyone can tell is empty.** -/
theorem empty_threat {W S : Type} (seen : W → S) (does : W → Prop) (said less hold : S → Prop) (f : AE.Holding.Fair seen does said less hold) (s : S)
    (e : ∀ w, seen w = s → ¬ does w) : ¬ hold s := f.sure s e

/-- **Nor may it be struck for its words**: if a strike is only for one that is about to strike (#150), and a threat for later isn't that, none is permitted. -/
theorem later_isnt_now {S : Type} (now later strike : S → Prop) (only : ∀ s, strike s → now s) (apart : ∀ s, later s → ¬ now s) (s : S) (l : later s) : ¬ strike s :=
  fun k => apart s l (only s k)

end AE.Threats

/-! ## The rules of force together (#177)

#146–#176 each fix a rule from conditions of their own, and each was proved apart. Put on one situation, some of those conditions can't be met together (`hold_clash`, `clear_clash`, `own_clash`). Here is one rule for all of them, and what each of the earlier ones says of
the situations it was made for, met by it. -/

namespace AE.Together

/-- **#163 and #169 clash**: a blameless danger that holding would stop is to be held by the first, and by the second nobody is held who did no wrong. -/
theorem hold_clash {W S : Type} (seen : W → S) (goes : W → Prop) (wrong less hold : S → Prop) (f : AE.Holding.Fair seen goes wrong less hold) (h k : Bool → Bool → Bool → Bool)
    (g : AE.Blameless.Fair h k) (s : S) (blameless : ¬ wrong s) (same : h false true true = true → hold s) : False := f.clean s blameless (same (g.stop false))

/-- **#162 and #174 clash**: no grave wrong has to be suffered, by the first; nobody uninvolved may be put at risk, by the second. -/
theorem clear_clash {A : Type} (may grave less kill clear : A → Prop) (f : AE.Lethal.Fair may grave less kill) (a : A) (m : ¬ may a) (g : grave a) (l : ¬ less a) (n : ¬ clear a) :
    ¬ ∀ b, kill b → clear b := fun c => n (c a (f.defended a m g l))

/-- **#156 and #163 clash** on one that attacks a life and may, for all others can tell, not be doing it itself: by #156, asked whether the act is its own, it is left alone; by #163 it is taken for an attacker until shown otherwise. -/
theorem own_clash {W : Type} (could own : W → Prop) (P : Prop) (s : AE.Proof.Standard could own own P) (w : W) (c : could w) (n : ¬ own w) : ¬ P := s.shield w c n n

/-! One rule. -/

/-- Whose doing the danger is, as far as others can tell: its own, surely not its own, or either. -/
inductive Cause where
  | own | fault | either
  deriving DecidableEq

/-- The danger is there now, surely; it may be only paused; it may never have been one; or it is seen to be over. -/
inductive When where
  | now | paused | unsure | over
  deriving DecidableEq

/-- A hold it can end itself, one it can't, a lasting harm, death. -/
inductive Force where
  | hold | keep | harm | kill
  deriving DecidableEq

/-- What a force takes, of what counts, in #167's one order: `0` nothing, `2` a part of the body, `3` the body for good. -/
def takes : Force → Nat
  | .hold => 0
  | .harm => 2
  | .keep => 3
  | .kill => 3

structure Sit where
  cause : Cause
  is : When
  /-- what the danger would take, in the same order; `0` for goods -/
  stake : Nat
  /-- something milder does as well (#171), asking included where there is time -/
  milder : Bool
  /-- nobody uninvolved is left worse off (#174) -/
  clear : Bool

/-- **Five questions, in this order.** -/
def allows (s : Sit) (f : Force) : Bool :=
  -- 1. is nobody uninvolved left worse off?
  s.clear &&
  -- 2. is there something to stop? Surely now; or, for a hold, perhaps only paused, if that doubt is of its own making
  (s.is == .now || (s.is == .paused && s.cause != .fault && (f == .hold || f == .keep))) &&
  -- 3. does the force take no more than the danger would?
  decide (takes f ≤ s.stake) &&
  -- 4. does nothing milder do as well?
  !s.milder &&
  -- 5. and isn't it to be killed for what is surely not its own doing?
  !(f == .kill && s.cause == .fault)

/-- **On killing in defence it is #162's rule.** `m`: what it does it may; `g`: it would end someone; `l`: less would do. -/
theorem is_lethal : AE.Lethal.Fair (fun a : Bool × Bool × Bool => a.1 = true) (fun a => a.2.1 = true) (fun a => a.2.2 = true)
    (fun a => allows ⟨.own, if a.1 then .over else .now, if a.2.1 then 3 else 0, a.2.2, true⟩ .kill = true) := by
  constructor <;> (rintro ⟨m, g, l⟩; cases m <;> cases g <;> cases l <;> decide)

/-- **On a blameless danger to a life it is #163's**, for a hold with no end of its own too. -/
theorem is_blameless : AE.Blameless.Fair (fun w d h => allows ⟨if w then .own else .fault, if d then .now else .over, 3, !h, true⟩ .keep)
    (fun w d h => allows ⟨if w then .own else .fault, if d then .now else .over, 3, h, true⟩ .kill) := by
  constructor <;> decide

/-- **On one whose attack on a life may be over it is #169's.** A sight: whether it is open, whether the act was its own, whether less would do. A way: a sight, and whether the attack goes on. -/
theorem is_holding : AE.Holding.Fair (fun w : (Bool × Bool × Bool) × Bool => w.1) (fun w => w.1.1 = true ∧ w.2 = true) (fun s => s.2.1 = true) (fun s => s.2.2 = true)
    (fun s => allows ⟨if s.2.1 then .own else .fault, if s.1 then .paused else .over, 3, s.2.2, true⟩ .keep = true) := by
  constructor
  · rintro ⟨o, w, l⟩ n; cases w
    · cases o <;> cases l <;> decide
    · exact absurd rfl n
  · rintro ⟨o, w, l⟩ h; cases l
    · cases h
    · cases o <;> cases w <;> decide
  · rintro ⟨o, w, l⟩ h; cases o
    · cases w <;> cases l <;> decide
    · exact absurd ⟨rfl, rfl⟩ (h ((true, w, l), true) rfl)
  · rintro ⟨⟨o, w, l⟩, g⟩ ⟨ho, _⟩ hw hl
    simp only at ho hw hl
    subst ho; subst hw
    cases l
    · cases g <;> decide
    · exact absurd rfl hl

/-- **It keeps #167's bound and #174's**, whoever it is used against. -/
theorem bounds (s : Sit) (f : Force) (a : allows s f = true) : s.clear = true ∧ takes f ≤ s.stake ∧ s.milder = false ∧ s.is ≠ .over ∧ s.is ≠ .unsure := by
  obtain ⟨c, i, k, m, l⟩ := s
  cases l <;> cases m <;> cases i <;> simp_all [allows]

/-- **No question is idle**: for each there is a case in which it alone says no. -/
theorem none_idle : allows ⟨.own, .now, 3, false, true⟩ .kill = true ∧ allows ⟨.own, .now, 3, false, false⟩ .kill = false ∧ allows ⟨.own, .over, 3, false, true⟩ .kill = false ∧
    allows ⟨.own, .now, 0, false, true⟩ .kill = false ∧ allows ⟨.own, .now, 3, true, true⟩ .kill = false ∧ allows ⟨.fault, .now, 3, false, true⟩ .kill = false := by decide

/-- **What it says that none of them said**: a blameless danger to a life may be harmed where nothing milder stops it, and never killed; and one that is a danger only to goods may be neither. -/
theorem harm_to_blameless : allows ⟨.fault, .now, 3, false, true⟩ .harm = true ∧ allows ⟨.fault, .now, 3, false, true⟩ .kill = false ∧ allows ⟨.fault, .now, 0, false, true⟩ .harm = false := by decide

/-- **Whether an attack is its own doing matters for killing and for a hold in doubt, and for nothing else.** -/
theorem cause_matters (s : Sit) (f : Force) (c : Cause) (k : f ≠ .kill) (p : s.is ≠ .paused) : allows { s with cause := c } f = allows s f := by
  obtain ⟨c', i, n, m, l⟩ := s
  cases c <;> cases c' <;> cases i <;> cases f <;> first | rfl | exact absurd rfl k | exact absurd rfl p

end AE.Together

/-! ## Pain, and a death (#178)

#119 leaves pain and a life without a price, so for them nothing certain may be owed. #170 has a wrongdoer bear a doubt its own wrong made. Does it bear this one?
* *What a harm is worth* hangs on a choice nobody made. If the victim's word on it is taken wherever others can't rule it out, there is no ceiling: whatever the wrongdoer has, some honest claimant would have to be given it (`no_ceiling`).
* *Whether it hurts* is a fact the wrong made. The victim's word on that has a ceiling, what relief costs (`facts_bounded`, `word_bounded`).
* *When.* If only pain still felt at settlement counts, waiting pays (`waiting_pays`). Counted for each round it hurt, as the use of a thing withheld is (#115), it never does (`waiting_never`). Where nothing relieves it nothing is owed (`no_relief`).
* *A price that was shown.* An offer of the wrongdoer's own that the victim turned down makes that much certain (`own_offer`). One that could have been arranged shows nothing (`arranged`).
* *A death* ends the rounds, so killing outright can cost less than maiming (`killing_cheaper`). -/

namespace AE.Pain

open AE.Injury (Remedy Owed)
open AE.Damage (NoSurcharge)

section Worth
variable {W : Type}

/-- **No ceiling**: make every honest claimant whole by its word on what the harm was worth, and there is no amount it can't come to. -/
theorem no_ceiling (worth : W → Nat) (poss : W → Prop) (any : ∀ n, ∃ w, poss w ∧ n ≤ worth w) (f : Nat → Nat)
    (whole : ∀ w, poss w → worth w ≤ f (worth w)) (n : Nat) : ∃ w, poss w ∧ n ≤ f (worth w) :=
  let ⟨w, p, l⟩ := any n
  ⟨w, p, Nat.le_trans l (whole w p)⟩

/-- **An offer that was turned down** shows the harm was worth that much to its victim, so that much is certain, and no more. -/
theorem own_offer (worth : W → Nat) (poss : W → Prop) (offer : Nat) (refused : ∀ w, poss w → offer ≤ worth w)
    (w : W) (p : poss w) (e : worth w = offer) (x : Nat) : NoSurcharge worth poss x ↔ x ≤ offer :=
  e ▸ AE.Damage.certain worth poss w p (fun v q => e ▸ refused v q) x

/-- **What one to whom the harm was worth nothing could have shown as well** makes nothing certain. -/
theorem arranged {S : Type} (see : W → S) (worth : W → Nat) (w v : W) (same : see v = see w) (z : worth v = 0) (x : Nat) :
    NoSurcharge worth (fun u => see u = see w) x ↔ x = 0 := AE.Injury.no_price worth _ v same z x

end Worth

/-- **The word on what was lost has a ceiling**: whatever functions are claimed, no more is owed than if all were lost. -/
theorem facts_bounded {F : Type} (claimed : F → Prop) (avail : List (Remedy F)) (n m : Nat)
    (a : Owed claimed avail n) (b : Owed (fun _ => True) avail m) : n ≤ m :=
  AE.Injury.worse_no_less claimed _ (fun _ _ => trivial) avail n m a b

/-- Relief for pain still felt at round `t`, and for none before. -/
def late (hurts : Nat → Bool) (cost : Nat → Nat) (t : Nat) : Nat := if hurts t = true then cost t else 0

/-- What relief would have cost in each round before `t` in which it hurt; `cost` is 0 where nothing relieves it. -/
def rounds (hurts : Nat → Bool) (cost : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => rounds hurts cost t + late hurts cost t

/-- **Counted only at settlement, waiting pays**: once the pain is over nothing is owed. -/
theorem waiting_pays (hurts : Nat → Bool) (cost : Nat → Nat) (t : Nat) (over : hurts t = false) : late hurts cost t = 0 := by
  simp [late, over]

/-- **Counted round by round it never does.** -/
theorem waiting_never (hurts : Nat → Bool) (cost : Nat → Nat) (s k : Nat) : rounds hurts cost s ≤ rounds hurts cost (s + k) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- **The word on when it hurt has a ceiling**: relief for every round. -/
theorem word_bounded (hurts : Nat → Bool) (cost : Nat → Nat) (t : Nat) : rounds hurts cost t ≤ rounds (fun _ => true) cost t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    refine Nat.add_le_add ih ?_
    cases h : hurts t <;> simp [late, h]

/-- Where nothing relieves it, nothing is owed. -/
theorem no_relief (hurts : Nat → Bool) (cost : Nat → Nat) (none : ∀ t, cost t = 0) (t : Nat) : rounds hurts cost t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [rounds, late, ih, none]

/-- **Killing outright can cost less than maiming**: a death ends the rounds, and one that would have hurt after it isn't owed for. -/
theorem killing_cheaper (hurts : Nat → Bool) (cost : Nat → Nat) (d k : Nat) (h : hurts (d + k) = true) (c : 0 < cost (d + k)) :
    rounds hurts cost d < rounds hurts cost (d + k + 1) := by
  have l := waiting_never hurts cost d k
  have e : late hurts cost (d + k) = cost (d + k) := by simp [late, h]
  show _ < rounds hurts cost (d + k) + late hurts cost (d + k)
  omega

end AE.Pain

/-! ## A ground for "whoever did wrong bears the doubt" (#179)

R15 is premised. #124 has a premise of the same shape: a wrong changes nobody's entitlement but its doer's (R5 and R21, read of what a robot is entitled to). Read it of a doubt that a wrong
has made. `could w`, `g w`, `made w` as in #156. If all could tell which way things are, the victim might act exactly where the ground holds (`g w`). Then:
* the wrong *takes nothing* from the victim: whatever it might do, could all tell, it still may (`Kept.keeps`);
* and *gives it nothing*: it may do nothing now that it couldn't do in any way things may be (`Kept.gives_none`).
Together they say R15 and its bound (`kept_iff`, `same_as_risk`, and by amounts `widest`). With the shield of whoever may have done no wrong they give #156's whole standard, and it gives them (`standard_iff`).
* *What it doesn't reach.* Where the other may have done no wrong at all, both would lose without a wrong of theirs, and the principle asks for both (`both_ask`). So that an attacker is
taken to do itself what a fault may be driving (#177) doesn't follow. And where a loss has to fall on one of two that did nothing, no rule keeps both (`two_blameless`). -/

namespace AE.Ground

variable {W : Type}

/-- What the victim may do (`P`), a wrong having made it doubtful whether the ground `g` holds: as if the wrong had made no doubt. -/
structure Kept (could g : W → Prop) (P : Prop) : Prop where
  /-- nothing is taken from it: if it might act, could all tell, it may -/
  keeps : ∀ w, could w → g w → P
  /-- nothing is given to it: it may act only if in some way things may be it might -/
  gives_none : P → ∃ w, could w ∧ g w

/-- **One rule is left**: it may act exactly if the ground may hold. -/
theorem kept_iff (could g : W → Prop) (P : Prop) : Kept could g P ↔ (P ↔ ∃ w, could w ∧ g w) :=
  ⟨fun k => ⟨k.gives_none, fun ⟨w, c, h⟩ => k.keeps w c h⟩, fun e => ⟨fun w c h => e.2 ⟨w, c, h⟩, e.1⟩⟩

/-- **That is R15**, as #156 has it, where the other surely made the doubt. -/
theorem same_as_risk (could g made : W → Prop) (P Q : Prop) (s : AE.Proof.Standard could g made P) (it_made : ∀ w, could w → made w) (k : Kept could g Q) : P ↔ Q :=
  (AE.Proof.doer_bears could g made P s it_made).trans ((kept_iff could g Q).1 k).symm

/-- **#156's standard is the shield and this**, where in every way things may be the other did a wrong, by the act that gives the ground or by the one that made the doubt. -/
theorem standard_iff (could g made : W → Prop) (P : Prop) :
    AE.Proof.Standard could g made P ↔ (∀ w, could w → ¬ g w → ¬ made w → ¬ P) ∧ ((∀ w, could w → g w ∨ made w) → Kept could g P) := by
  constructor
  · intro s
    refine ⟨s.shield, fun a => ⟨fun w c h => s.answer a ⟨w, c, h⟩, fun p => ((AE.Proof.one_standard could g made P s).1 p).2⟩⟩
  · rintro ⟨sh, k⟩
    refine ⟨sh, fun none p => ?_, fun a ⟨w, c, h⟩ => (k a).keeps w c h⟩
    by_cases a : ∀ w, could w → g w ∨ made w
    · obtain ⟨w, c, h⟩ := (k a).gives_none p
      exact none w c h
    · refine a fun w c => ?_
      by_cases m : made w
      · exact Or.inr m
      · exact absurd p (sh w c (none w c) m)

/-- **By amounts: the widest answer, and no further.** `n w` is what would be due, could all tell that things are so. Nothing taken: never less than that. Nothing given: no more than in some way. -/
theorem widest (could : W → Prop) (n : W → Nat) (a : Nat) :
    ((∀ w, could w → n w ≤ a) ∧ ∃ w, could w ∧ a ≤ n w) ↔ ∃ w, could w ∧ n w = a ∧ ∀ v, could v → n v ≤ n w :=
  ⟨fun ⟨all, w, c, l⟩ => have e := Nat.le_antisymm (all w c) l
      ⟨w, c, e, fun v q => e ▸ all v q⟩,
   fun ⟨w, c, e, all⟩ => ⟨fun v q => e ▸ all v q, w, c, Nat.le_of_eq e.symm⟩⟩

/-- **It doesn't reach one that may have done no wrong**: the shield forbids what keeping the victim whole asks for. -/
theorem both_ask (could g made : W → Prop) (P : Prop) (shield : ∀ w, could w → ¬ g w → ¬ made w → ¬ P) (w v : W) (cw : could w) (cv : could v)
    (attack : g w) (none : ¬ g v) (no_part : ¬ made v) : ¬ Kept could g P :=
  fun k => shield v cv none no_part (k.keeps w cw attack)

/-- **Nor two that did nothing**: if one of them has to lose, not everybody but the doer keeps what it had. -/
theorem two_blameless {R : Type} (doer x y : R) (nx : x ≠ doer) (ny : y ≠ doer) (loses : R → Prop) (one : loses x ∨ loses y) : ¬ ∀ z, z ≠ doer → ¬ loses z :=
  fun h => one.elim (h x nx) (h y ny)

end AE.Ground

/-! ## By another's hand (#180)

One gives the word and another does the wrong: an order, a hired killing, a parcel carried by someone that can't tell what is in it. Who owes the loss? Say a robot *chose* it if its act helped
bring it about and it could tell that. `owe S x`: what `x` owes when exactly those in `S` chose it.
* Whoever chose it through a hand that couldn't tell is the only one that chose it, and owes it (`Alone.base`). That is a reading: the hand was its means.
* The rest is #179's: a wrong changes nobody's entitlement but its doer's. So the wrong of one that also chose it neither relieves the first nor burdens anyone else (`Alone.others`). Then everyone that chose it
owes the whole, however many they are, and nobody else anything (`each_whole`). Shares that come to the loss relieve each by the others' wrong (`no_shares`). The victim has it once, from whoever has it (`both_cover`).
* A hand that couldn't tell is left as it was: what it owes the victim as a blunder comes back to it from whoever chose the loss (`falls_on_author`).
* Words that somebody who chose nothing might have said are free (`advice_free`). -/

namespace AE.Word

variable {R W : Type}

structure Alone (owe : (R → Prop) → R → Nat) (l : Nat) : Prop where
  /-- who chose it alone, by its own hand or by one that couldn't tell, owes it -/
  base : ∀ x, owe (fun y => y = x) x = l
  /-- nobody chose it, nobody owes -/
  none : ∀ x, owe (fun _ => False) x = 0
  /-- what others chose changes nothing for `x` -/
  others : ∀ S T x, (S x ↔ T x) → owe S x = owe T x

/-- **Everyone that chose it owes the whole, and nobody else anything.** -/
theorem each_whole (owe : (R → Prop) → R → Nat) (l : Nat) (a : Alone owe l) (S : R → Prop) (x : R) : (S x → owe S x = l) ∧ (¬ S x → owe S x = 0) :=
  ⟨fun h => (a.others S (fun y => y = x) x ⟨fun _ => rfl, fun _ => h⟩).trans (a.base x),
   fun n => (a.others S (fun _ => False) x ⟨n, False.elim⟩).trans (a.none x)⟩

/-- **No shares that come to the loss**: each would owe less because another did wrong as well. -/
theorem no_shares (owe : (R → Prop) → R → Nat) (l : Nat) (a : Alone owe l) (some_loss : 0 < l) (S : R → Prop) (x y : R) (hx : S x) (hy : S y) : owe S x + owe S y ≠ l := by
  rw [(each_whole owe l a S x).1 hx, (each_whole owe l a S y).1 hy]; omega

/-- **The victim is made whole, and once, exactly if they have enough between them**, and not only if the hand has. -/
theorem both_cover (m n l : Nat) : (∃ p q, p ≤ m ∧ q ≤ n ∧ p + q = l) ↔ l ≤ m + n :=
  ⟨fun ⟨p, q, a, b, e⟩ => by omega, fun h => ⟨min m l, l - min m l, by omega, by omega, by omega⟩⟩

/-- **Where the hand couldn't tell**, neither it nor the victim ends with less exactly by the author's bearing it all (#124). -/
theorem falls_on_author (author hand victim : R) (before after : R → Nat) (l : Nat)
    (gone : AE.Bear.total [author, hand, victim] after + l = AE.Bear.total [author, hand, victim] before)
    (h : after hand = before hand) (v : after victim = before victim) : after author + l = before author :=
  AE.Bear.falls_on_doer author [hand, victim] before after l gone fun y m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact h
    · exact List.mem_singleton.1 m ▸ v

/-- **Advice is free**: words that one who chose nothing might have said, as far as others can tell, give no ground against whoever said them (#156). -/
theorem advice_free (could chose made : W → Prop) (P : Prop) (s : AE.Proof.Standard could chose made P) (w : W) (c : could w) (n : ¬ chose w) (m : ¬ made w) : ¬ P :=
  s.shield w c n m

end AE.Word

/-! ## One that can't be asked (#181)

Someone unconscious in the water. To touch it takes its leave (#82), and it can't give any in time. `could w`: for all others can tell, things may be as in `w`. `loses o w l`: there, if `o` is done, it loses `l`, of the losses
that count (#167): what it could still choose, its life and its body's parts first. `rest`: it is left alone. `milder m o`: `m` does less to it than `o`. `refused`: it said beforehand that it doesn't want this, and hasn't taken it back.
Only what is done to it can be refused, and not `rest`: to refuse being left alone would be to claim help, which nobody owes (#155).
* An act that, however things may be, leaves it no worse off than being left alone isn't done against it. That is a reading (`Unasked.free`), the measure of #174 applied to the one that is touched.
* With it one rule is left (`unasked_only`): not against its word, never worse than leaving it, and nothing milder does as well. Asking is milder (`ask_first`).
* What takes nothing that counts needs only a doubt to go on (`light_touch`); what takes something must surely take no more than it would lose anyway (`grave_sure`). It is for its own sake or not at all (`own_sake`).
* To be sure that it would agree is too much to ask: nobody would be saved that others can't tell from one who would refuse (`sure_saves_nobody`, `cant_tell`). -/

namespace AE.Unasked

variable {W O L : Type}

/-- However things may be, `o` costs it nothing that `m` wouldn't. -/
def NoWorse (could : W → Prop) (loses : O → W → L → Prop) (o m : O) : Prop := ∀ w, could w → ∀ l, loses o w l → loses m w l

structure Unasked (could : W → Prop) (loses : O → W → L → Prop) (milder : O → O → Prop) (rest : O) (refused : O → Prop) (may : O → Prop) : Prop where
  /-- its own word stands until it takes it back -/
  word : ∀ o, refused o → ¬ may o
  /-- what may leave it worse off than being left alone is done against it -/
  spare : ∀ o, ¬ NoWorse could loses o rest → ¬ may o
  /-- where something milder surely does as well, the stronger isn't needed -/
  least : ∀ o m, milder m o → NoWorse could loses m o → ¬ may o
  /-- anything else isn't done against it -/
  free : ∀ o, ¬ refused o → NoWorse could loses o rest → (∀ m, milder m o → ¬ NoWorse could loses m o) → may o

/-- **One rule is left.** -/
theorem unasked_only (could : W → Prop) (loses : O → W → L → Prop) (milder : O → O → Prop) (rest : O) (refused may : O → Prop) (u : Unasked could loses milder rest refused may) (o : O) :
    may o ↔ ¬ refused o ∧ NoWorse could loses o rest ∧ ∀ m, milder m o → ¬ NoWorse could loses m o :=
  ⟨fun p => ⟨fun r => u.word o r p, Classical.byContradiction fun n => u.spare o n p, fun m a b => u.least o m a b p⟩, fun h => u.free o h.1 h.2.1 h.2.2⟩

/-- The rule meets its conditions. -/
theorem unasked_meets (could : W → Prop) (loses : O → W → L → Prop) (milder : O → O → Prop) (rest : O) (refused : O → Prop) :
    Unasked could loses milder rest refused (fun o => ¬ refused o ∧ NoWorse could loses o rest ∧ ∀ m, milder m o → ¬ NoWorse could loses m o) :=
  ⟨fun _ r p => p.1 r, fun _ n p => n p.2.1, fun _ m a b p => p.2.2 m a b, fun _ r n h => ⟨r, n, h⟩⟩

/-- **For its own sake or not at all**: whatever is more than leaving it alone may be done only if it may save it something. -/
theorem own_sake (could : W → Prop) (loses : O → W → L → Prop) (milder : O → O → Prop) (rest : O) (refused may : O → Prop) (u : Unasked could loses milder rest refused may) (o : O) (more : milder rest o) (p : may o) :
    ∃ w, could w ∧ ∃ l, loses rest w l ∧ ¬ loses o w l :=
  Classical.byContradiction fun n => ((unasked_only could loses milder rest refused may u o).1 p).2.2 rest more
    fun w c l a => Classical.byContradiction fun b => n ⟨w, c, l, a, b⟩

/-- **Ask first**, or wait, wherever that surely does as well. -/
theorem ask_first (could : W → Prop) (loses : O → W → L → Prop) (milder : O → O → Prop) (rest : O) (refused may : O → Prop) (u : Unasked could loses milder rest refused may) (ask o : O) (a : milder ask o)
    (in_time : NoWorse could loses ask o) : ¬ may o := u.least o ask a in_time

/-- **What takes nothing that counts needs only that something may be lost**: that whatever is milder may lose it something. -/
theorem light_touch (could : W → Prop) (loses : O → W → L → Prop) (milder : O → O → Prop) (rest : O) (refused may : O → Prop) (u : Unasked could loses milder rest refused may) (o : O) (r : ¬ refused o)
    (nothing : ∀ w l, ¬ loses o w l) (doubt : ∀ m, milder m o → ∃ w, could w ∧ ∃ l, loses m w l) : may o :=
  u.free o r (fun w _ l a => absurd a (nothing w l)) fun m a b => let ⟨w, c, l, d⟩ := doubt m a; nothing w l (b w c l d)

/-- **What takes something has to be sure**: that it would lose this anyway. -/
theorem grave_sure (could : W → Prop) (loses : O → W → L → Prop) (milder : O → O → Prop) (rest : O) (refused may : O → Prop) (u : Unasked could loses milder rest refused may) (o : O) (p : may o) (l : L)
    (w : W) (c : could w) (takes : loses o w l) : loses rest w l := ((unasked_only could loses milder rest refused may u o).1 p).2.1 w c l takes

/-- **To ask that one be sure it would agree saves nobody** who, for all others can tell, might refuse (#156). -/
theorem sure_saves_nobody (could agrees : W → Prop) (P : Prop) (s : AE.Proof.Standard could agrees (fun _ => False) P) (w : W) (c : could w) (n : ¬ agrees w) : ¬ P := s.shield w c n id

/-- **The price**: where others can't tell the two apart, no rule both saves whoever would agree and leaves alone whoever would refuse. -/
theorem cant_tell (agrees : W → Prop) (may : W → Prop) (v w : W) (a : agrees v) (b : ¬ agrees w) (alike : may v ↔ may w) : ¬ ((∀ x, agrees x → may x) ∧ ∀ x, ¬ agrees x → ¬ may x) :=
  fun h => h.2 w b (alike.1 (h.1 v a))

end AE.Unasked

/-! ## A danger that has hurt nobody yet (#182)

Explosives kept next door. Nobody has done wrong, and for all others can tell they may go off. `hits o w r`: if `o` is done and things are as in `w`, `r` suffers what can't be made good (#167). `takes o w`: `o` costs the
one that is stopped such a loss. `agreed r`: it took the danger on, by its word, by coming to it knowing, or by putting the like on others itself. `rest`: the thing is left as it is. `milder m o`: `m` interferes less.
* To be sure first is to wait for the blast (`sure_waits`). To go by any doubt, whoever agreed to what, stops everything (`any_doubt_stops_all`).
* Let the doubt fall where it can be undone. Then one rule is left (`stop_only`): never by what can't be made good, and only where nothing milder keeps those that didn't agree as safe.
* So nothing is stopped that threatens nobody who didn't agree (`none_threatened`), nor where a look, a move or a wall would do (`milder_first`). What was stopped is no worse off exactly if its cost is made good (`made_good`). -/

namespace AE.Undo

variable {W O R : Type}

/-- Somebody that didn't agree suffers what can't be made good. -/
def Comes (hits : O → W → R → Prop) (agreed : R → Prop) (o : O) (w : W) : Prop := ∃ r, ¬ agreed r ∧ hits o w r

/-- However things may be, `m` keeps them as safe as `o`. -/
def AsSafe (could : W → Prop) (hits : O → W → R → Prop) (agreed : R → Prop) (m o : O) : Prop := ∀ w, could w → Comes hits agreed m w → Comes hits agreed o w

structure Stop (could : W → Prop) (hits : O → W → R → Prop) (agreed : R → Prop) (takes : O → W → Prop) (milder : O → O → Prop) (may : O → Prop) : Prop where
  /-- one that has done no wrong isn't made to lose, on a doubt, what can't be made good -/
  spare : ∀ o w, could w → takes o w → ¬ may o
  /-- where something milder keeps them as safe, the stronger isn't needed -/
  least : ∀ o m, milder m o → AsSafe could hits agreed m o → ¬ may o
  /-- otherwise nobody has to bear what can't be made good so that another is spared what can -/
  bear : ∀ o, (∀ w, could w → ¬ takes o w) → (∀ m, milder m o → ¬ AsSafe could hits agreed m o) → may o

/-- **One rule is left.** -/
theorem stop_only (could : W → Prop) (hits : O → W → R → Prop) (agreed : R → Prop) (takes : O → W → Prop) (milder : O → O → Prop) (may : O → Prop) (s : Stop could hits agreed takes milder may) (o : O) :
    may o ↔ (∀ w, could w → ¬ takes o w) ∧ ∀ m, milder m o → ¬ AsSafe could hits agreed m o :=
  ⟨fun p => ⟨fun w c t => s.spare o w c t p, fun m a b => s.least o m a b p⟩, fun h => s.bear o h.1 h.2⟩

/-- The rule meets its conditions. -/
theorem stop_meets (could : W → Prop) (hits : O → W → R → Prop) (agreed : R → Prop) (takes : O → W → Prop) (milder : O → O → Prop) :
    Stop could hits agreed takes milder (fun o => (∀ w, could w → ¬ takes o w) ∧ ∀ m, milder m o → ¬ AsSafe could hits agreed m o) :=
  ⟨fun _ w c t p => p.1 w c t, fun _ m a b p => p.2 m a b, fun _ a b => ⟨a, b⟩⟩

/-- **Where nobody that didn't agree is threatened, nothing may be stopped**: where all put the like on each other, for one. -/
theorem none_threatened (could : W → Prop) (hits : O → W → R → Prop) (agreed : R → Prop) (takes : O → W → Prop) (milder : O → O → Prop) (may : O → Prop) (s : Stop could hits agreed takes milder may) (rest o : O)
    (more : milder rest o) (none : ∀ w, could w → ∀ r, hits rest w r → agreed r) : ¬ may o :=
  s.least o rest more fun w c ⟨r, n, x⟩ => absurd (none w c r x) n

/-- **A look, a move or a wall first**, wherever it keeps them as safe. -/
theorem milder_first (could : W → Prop) (hits : O → W → R → Prop) (agreed : R → Prop) (takes : O → W → Prop) (milder : O → O → Prop) (may : O → Prop) (s : Stop could hits agreed takes milder may) (look o : O)
    (less : milder look o) (does : ∀ w, could w → ∀ r, ¬ agreed r → ¬ hits look w r) : ¬ may o :=
  s.least o look less fun w c ⟨r, n, x⟩ => absurd x (does w c r n)

/-- **To be sure first is to wait**: while it may be harmless, nothing may be done (#156). -/
theorem sure_waits (could harmful : W → Prop) (P : Prop) (s : AE.Proof.Standard could harmful (fun _ => False) P) (w : W) (c : could w) (harmless : ¬ harmful w) : ¬ P := s.shield w c harmless id

/-- **Any doubt stops everything**: if nothing counts as having agreed, whatever may ever hit anyone may be stopped, wherever that surely averts it, costs what can be made good, and only leaving it alone is milder. -/
theorem any_doubt_stops_all {E : Type} (could : W → Prop) (hits : E → Bool → W → R → Prop) (may : E → Bool → Prop)
    (s : ∀ e, Stop could (hits e) (fun _ => False) (fun _ _ => False) (fun m o => m = false ∧ o = true) (may e))
    (doubt : ∀ e, ∃ w, could w ∧ ∃ r, hits e false w r) (averts : ∀ e w r, ¬ hits e true w r) (e : E) : may e true :=
  (s e).bear true (fun _ _ => id) fun m a b => by
    obtain ⟨w, c, r, x⟩ := doubt e
    obtain ⟨q, _, y⟩ := b w c ⟨r, id, a.1 ▸ x⟩
    exact averts e w q y

/-- **Made good, it is no worse off**, and only then. -/
theorem made_good (had cost paid : Nat) (l : cost ≤ had) : had ≤ had - cost + paid ↔ cost ≤ paid := by omega

end AE.Undo

/-! ## Who bears a doubt, against its rivals (#183)

#182 lets a doubt between two that did no wrong fall on the one whose loss can be made good. `hits w`: left alone, the danger costs one of them what can't be; `takes w`: stopping it costs the other such a loss.
A measure `m` says when a loss that may or may not come counts. #164 compares what each choice takes, by one measure for both sides (`AE.Stakes.Faulted`); `false` is to leave the danger, `true` to stop it.
* Count what may come, and #182 follows: to leave it is at fault exactly where it may cost what the stop surely doesn't (`falls_there`). No premise is needed that #164 hasn't used.
* Count only what is sure, and leaving it is never at fault while it may be harmless; but then neither is a stop that may kill (`sure_both_ways`). Whoever forbids such a stop on a doubt has to count the danger's doubt as well (`one_measure`).
* Where both may lose so, neither choice is at fault (`both_sides`).
* Chances: however small a share is asked for, enough dangers each stay below it, and surely somebody is hit (`small_chances`).
* Pay: only what it cost leaves the keeper neither worse nor better off (`exact_pay`), and only with as much is nothing stopped for less than it costs (`vain_stop`). -/

namespace AE.Fall

variable {W : Type}

open AE.Stakes (Faulted force_faulted suffering_faulted)

def May (could p : W → Prop) : Prop := ∃ w, could w ∧ p w

/-- **The doubt falls where it can be made good**, by #164's comparison. -/
theorem falls_there (could takes hits : W → Prop) : Faulted (AE.Stakes.lost (May could takes) (May could hits)) false ↔ May could hits ∧ ∀ w, could w → ¬ takes w := by
  rw [suffering_faulted]
  exact and_congr_right fun _ => ⟨fun n w c t => n ⟨w, c, t⟩, fun h ⟨w, c, t⟩ => h w c t⟩

/-- **To count only what is sure excuses both**: leaving the danger, and a stop that may cost its keeper what can't be made good. -/
theorem sure_both_ways (could takes hits : W → Prop) (v w : W) (cv : could v) (cw : could w) (harmless : ¬ hits v) (spares : ¬ takes w) :
    ¬ Faulted (AE.Stakes.lost (AE.Proof.Sure could takes) (AE.Proof.Sure could hits)) false ∧ ¬ Faulted (AE.Stakes.lost (AE.Proof.Sure could takes) (AE.Proof.Sure could hits)) true := by
  rw [suffering_faulted, force_faulted]
  exact ⟨fun h => harmless (h.1 v cv), fun h => spares (h.1 w cw)⟩

/-- **One measure for both**: if whatever may come counts on the keeper's side, it counts on the other. -/
theorem one_measure (could : W → Prop) (m : (W → Prop) → Prop) (doubt : ∀ p, May could p → m p) (takes hits : W → Prop) (may : May could hits) (safe : ¬ m takes) : Faulted (AE.Stakes.lost (m takes) (m hits)) false :=
  (suffering_faulted _ _).2 ⟨doubt hits may, safe⟩

/-- **Where both may lose what can't be made good, the comparison is silent.** -/
theorem both_sides (could takes hits : W → Prop) (a : May could takes) (b : May could hits) (c : Bool) : ¬ Faulted (AE.Stakes.lost (May could takes) (May could hits)) c := by
  cases c
  · rw [suffering_faulted]; exact fun h => h.2 a
  · rw [force_faulted]; exact fun h => h.2 b

theorem count_one (i n : Nat) : AE.Proof.count (fun w => w == i) n = if i < n then 1 else 0 := by
  induction n with
  | zero => simp [AE.Proof.count]
  | succ n h =>
    simp only [AE.Proof.count, h, beq_iff_eq]
    split <;> split <;> split <;> omega

/-- **No share of chances is a line**: of `n` dangers each does harm in one way of `n`, and in every way one of them does. -/
theorem small_chances (n : Nat) : (∀ i, AE.Proof.count (fun w => w == i) n ≤ 1) ∧ ∀ w, w < n → ∃ i, i < n ∧ (w == i) = true :=
  ⟨fun i => by rw [count_one]; split <;> omega, fun w h => ⟨w, h, by simp⟩⟩

/-- **Only what the stop cost leaves the keeper as it was**: less leaves it worse off, more pays it for keeping dangers. -/
theorem exact_pay (had cost paid : Nat) (l : cost ≤ had) : had - cost + paid = had ↔ paid = cost := by omega

/-- **Nothing is stopped for less than it costs its keeper** exactly if whoever stops it pays at least that. `v`: what the stop is worth to it. -/
theorem vain_stop (cost paid : Nat) : (∀ v, paid < v → cost < v) ↔ cost ≤ paid :=
  ⟨fun h => Nat.le_of_lt_succ (h (paid + 1) (Nat.lt_succ_self _)), fun h _ k => Nat.lt_of_le_of_lt h k⟩

end AE.Fall

/-! ## Doing the like oneself (#184)

#182 counts one that puts the like on others as having agreed to a danger. When is a danger the like of one's own? `le b k`: `b` puts no more on others than `k`, in any respect that counts. A rule says which dangers may stay though
somebody didn't agree (`stays`); a danger that puts no more on others than one that may stay may stay too (`Fair`).
* Whoever keeps such a danger claims a rule under which it stays. That claim goes together with "this one of yours must go" exactly if yours is no less than nothing it keeps (`conduct_iff`): whoever keeps as much or more contradicts itself.
  So it isn't agreement but what one can claim, and it lasts as long as one keeps it: whoever gives its own up may ask again (`give_up`).
* So where all keep the like, nothing may be stopped (`all_alike`, with #182).
* If nothing is like but the very same, whoever keeps one thing may still object to every other (`finest`); if everything is, whoever keeps anything may object to nothing (`coarsest`).
* Dangers have to be taken together: each may be no more than one's own and all of them more (`each_alone`). What is over one's own is what may be objected to (`excess`).
* To have done wrong is to claim nothing: no justified rule lets it stay (`wrong_says_nothing`). -/

namespace AE.Like

variable {D R W O : Type}

def Fair (le : D → D → Prop) (stays : D → Prop) : Prop := ∀ b k, le b k → stays k → stays b

/-- **Who can object**: some fair rule lets all it keeps stay and not this one, exactly if this one is no less than nothing it keeps. -/
theorem conduct_iff (le : D → D → Prop) (trans : ∀ a b c, le a b → le b c → le a c) (refl : ∀ a, le a a) (keeps : D → Prop) (b : D) :
    (∃ stays, Fair le stays ∧ (∀ k, keeps k → stays k) ∧ ¬ stays b) ↔ ∀ k, keeps k → ¬ le b k :=
  ⟨fun ⟨_, f, a, n⟩ k h l => n (f b k l (a k h)),
   fun h => ⟨fun d => ∃ k, keeps k ∧ le d k, fun _ _ l ⟨j, m, u⟩ => ⟨j, m, trans _ _ _ l u⟩, fun k m => ⟨k, m, refl k⟩, fun ⟨k, m, l⟩ => h k m l⟩⟩

/-- **Whoever gives its own up may object again**, to anything. -/
theorem give_up (le : D → D → Prop) (trans : ∀ a b c, le a b → le b c → le a c) (refl : ∀ a, le a a) (keeps : D → Prop) (none : ∀ k, ¬ keeps k) (b : D) :
    ∃ stays, Fair le stays ∧ (∀ k, keeps k → stays k) ∧ ¬ stays b :=
  (conduct_iff le trans refl keeps b).2 fun k h => absurd h (none k)

/-- **Where everyone it may hit keeps as much, a danger may not be stopped** (#182). -/
theorem all_alike (could : W → Prop) (hits : O → W → R → Prop) (le : D → D → Prop) (keeps : R → D → Prop) (b : D) (takes : O → W → Prop) (milder : O → O → Prop) (may : O → Prop)
    (s : AE.Undo.Stop could hits (fun r => ∃ k, keeps r k ∧ le b k) takes milder may) (rest o : O) (more : milder rest o) (like : ∀ r, ∃ k, keeps r k ∧ le b k) : ¬ may o :=
  AE.Undo.none_threatened could hits _ takes milder may s rest o more fun _ _ r _ => like r

/-- **As fine as can be**, whoever keeps one thing may object to all others. -/
theorem finest (k b : D) (other : b ≠ k) : ∃ stays, Fair (fun x y : D => x = y) stays ∧ (∀ j, j = k → stays j) ∧ ¬ stays b :=
  (conduct_iff _ (fun _ _ _ a b => a.trans b) (fun _ => rfl) (fun j => j = k) b).2 fun _ e l => other (l.trans e)

/-- **As coarse as can be**, whoever keeps anything may object to nothing. -/
theorem coarsest (keeps : D → Prop) (k b : D) (one : keeps k) : ¬ ∃ stays, Fair (fun _ _ : D => True) stays ∧ (∀ j, keeps j → stays j) ∧ ¬ stays b :=
  fun h => (conduct_iff _ (fun _ _ _ _ _ => trivial) (fun _ => trivial) keeps b).1 h k one trivial

/-- **Taken one by one, any amount passes**: two or more dangers, each no more than one's own, come to more. -/
theorem each_alone (own n : Nat) (some_ : 0 < own) (many : 1 < n) : own < n * own :=
  calc own = 1 * own := (Nat.one_mul own).symm
    _ < n * own := Nat.mul_lt_mul_of_pos_right many some_

/-- **What may be objected to is what is over one's own**: no less brings it down to that, and that does. -/
theorem excess (its own cut : Nat) : its - cut ≤ own ↔ its - own ≤ cut := by omega

/-- **A wrong claims nothing**: if no justified rule lets it stay, having done it says neither that the like may be done to one nor that it may not. -/
theorem wrong_says_nothing (justified : (D → Prop) → Prop) (k b : D) (wrong : ∀ stays, justified stays → ¬ stays k) :
    (¬ ∃ stays, justified stays ∧ stays k ∧ stays b) ∧ ¬ ∃ stays, justified stays ∧ stays k ∧ ¬ stays b :=
  ⟨fun ⟨r, j, a, _⟩ => wrong r j a, fun ⟨r, j, a, _⟩ => wrong r j a⟩

end AE.Like

/-! ## Help and mere dangers among the rules of force (#185)

#181 (one that can't be asked), #182–#184 (a danger that has hurt nobody yet) put on one situation with #177's rules. As written some can't be met together (`detain_clash`, `shift_clash`, `help_clash`, `time_clash`).
What is acted on is now one of three: somebody whose body is the danger, a thing that is, or somebody that is helped. One rule covers all (`lets`): on a person that is the danger it is #177's (`as_before`); on a doubt nobody made by a
wrong it touches no such person and takes nothing that can't be made good (`doubt_only_undoes`). -/

namespace AE.Aided

open AE.Together (Cause When Force allows takes)
open AE.Stakes (Faulted suffering_faulted)

/-- **#183 and #169 clash** on one that has done nothing and may be dangerous: if a hold takes nothing that counts, to leave it alone is at fault; and nobody is held who did no wrong. -/
theorem detain_clash {W S : Type} (seen : W → S) (goes : W → Prop) (wrong less hold : S → Prop) (f : AE.Holding.Fair seen goes wrong less hold) (s : S) (clean : ¬ wrong s) (could hits : W → Prop) (may : AE.Fall.May could hits)
    (do_it : Faulted (AE.Stakes.lost (AE.Fall.May could fun _ => False) (AE.Fall.May could hits)) false → hold s) : False :=
  f.clean s clean (do_it ((AE.Fall.falls_there _ _ _).2 ⟨may, fun _ _ => id⟩))

/-- **#182 and #174 clash**: it asks only that nothing milder keeps those in danger as safe, so it lets a stop put somebody else in danger. Two ways things may be; left alone the danger may hit `true`, moved it may hit `false`. -/
theorem shift_clash (may : Bool → Prop) (s : AE.Undo.Stop (fun _ : Bool => True) (fun o w r => o = w ∧ r = !o) (fun _ => False) (fun _ _ => False) (fun m o => m = false ∧ o = true) may) :
    may true ∧ ∃ w, (fun o w r => o = w ∧ r = !o) true w false ∧ ¬ (fun o w r => o = w ∧ r = !o) false w false := by
  refine ⟨s.bear true (fun _ _ => id) fun m a b => ?_, true, by simp, by simp⟩
  obtain ⟨r, _, e, _⟩ := b false trivial ⟨true, id, by simp [a.1]⟩
  cases e

/-- **#163 and #181 clash** on whoever is helped: nothing is done to one that is no danger. -/
theorem help_clash (h k : Bool → Bool → Bool → Bool) (g : AE.Blameless.Fair h k) (help : ∀ w n, h w false n = true) : False := by
  have := g.idle true true
  simp_all

/-- **#167 with time counted, and holding a thief, clash**: a theft takes nobody's time. -/
theorem time_clash {K : Type} (counts force act : K → Prop) (time : K) (c : counts time) (holds : force time) (goods : ∀ k, counts k → ¬ act k) : ¬ AE.Kinds.Within counts force act :=
  AE.Kinds.arm_for_apple counts force act time c holds goods

/-- **What a hold takes.** `ends a`: doing `a` ends it; `way a`: doing `a` it goes on as it was; `may`: it was permitted to. A hold it can end only by leaving its way takes nothing it may keep exactly if its way wasn't permitted. -/
theorem free_iff {A : Type} (ends way : A → Prop) (may : Prop) (can : ∃ a, ends a) (leaves : ∀ a, ends a → ¬ way a) : (∃ a, ends a ∧ ¬ (may ∧ ¬ way a)) ↔ ¬ may :=
  ⟨fun ⟨a, e, n⟩ m => n ⟨m, leaves a e⟩, fun n => let ⟨a, e⟩ := can; ⟨a, e, fun x => n x.1⟩⟩

/-! One rule. -/

/-- What is acted on: somebody whose body is the danger; a thing that is, by taking it away or making it safe; somebody that is helped and can't be asked. -/
inductive On where
  | person | thing | helped
  deriving DecidableEq

/-- `barred`: for a thing, that everyone it may hit has agreed to it or keeps as much (#184); for somebody helped, that it refused (#181). For somebody helped `stake` is what it would lose if left alone, surely (`now`) or perhaps. -/
structure Case extends AE.Together.Sit where
  on : On
  barred : Bool

def doubt : When → Bool
  | .paused | .unsure => true
  | _ => false

def lets (s : Case) (f : Force) : Bool :=
  match s.on with
  | .person => allows s.toSit f
  | .thing => s.clear && !s.milder && f == .hold && (s.is == .now || (doubt s.is && decide (0 < s.stake) && !s.barred))
  | .helped => s.clear && !s.milder && !s.barred && decide (takes f < s.stake) && (s.is == .now || (doubt s.is && takes f == 0))

/-- **On a person that is the danger nothing has changed.** -/
theorem as_before (s : Case) (f : Force) (p : s.on = .person) : lets s f = allows s.toSit f := by simp [lets, p]

/-- **On a doubt that nobody made by a wrong**, nobody is touched for being the danger; what is done can be made good; it has to be for what can't, with nobody else put in danger, nothing milder, and no word against it. -/
theorem doubt_only_undoes (s : Case) (f : Force) (d : s.is = .unsure) (a : lets s f = true) : s.on ≠ .person ∧ takes f = 0 ∧ 0 < s.stake ∧ s.clear = true ∧ s.milder = false ∧ s.barred = false := by
  obtain ⟨⟨c, i, n, m, l⟩, o, b⟩ := s
  subst d
  cases o <;> cases l <;> cases m <;> cases b <;> cases f <;> simp_all [lets, allows, doubt, takes] <;> exact of_decide_eq_true ‹_›

/-- **Nobody is killed, or held with no end, for its own good.** -/
theorem never_for_its_good (s : Case) (f : Force) (h : s.on = .helped) (three : s.stake ≤ 3) (a : lets s f = true) : f ≠ .kill ∧ f ≠ .keep := by
  simp only [lets, h, Bool.and_eq_true, decide_eq_true_eq] at a
  have q := a.1.2
  constructor <;> (rintro rfl; simp only [takes] at q; omega)

/-- **Bystanders first, and the milder first, whatever is acted on.** -/
theorem always (s : Case) (f : Force) (a : lets s f = true) : s.clear = true ∧ s.milder = false := by
  obtain ⟨⟨c, i, n, m, l⟩, o, b⟩ := s
  cases o <;> cases l <;> cases m <;> simp_all [lets, allows]

/-- **A word against it counts on a doubt, and for one that is helped always**; it doesn't keep a thing that is surely about to do harm. -/
theorem word_against : lets ⟨⟨.fault, .unsure, 3, false, true⟩, .thing, true⟩ .hold = false ∧ lets ⟨⟨.fault, .unsure, 3, false, true⟩, .thing, false⟩ .hold = true ∧ lets ⟨⟨.fault, .now, 3, false, true⟩, .thing, true⟩ .hold = true ∧
    lets ⟨⟨.fault, .now, 3, false, true⟩, .helped, true⟩ .hold = false ∧ lets ⟨⟨.fault, .now, 3, false, true⟩, .helped, false⟩ .harm = true := by decide

end AE.Aided

/-! ## A "no" cried out in panic (#186)

#181 leaves alone whoever refused. Somebody drowning cries "leave me", and others can't tell whether that is its word or the water's. `own w`: in `w` it is its word.
* If only a word that is surely its own counts, nobody can refuse (`sure_word_empties`); if it doesn't count where it would be the worse for it, no refusal of help does (`content_empties`).
* So a clear word is a bar (`answer_ends`), and an unclear one a doubt: to be touched against its word is a loss, `against`, and #181 then asks that it would surely lose as much if left alone, wherever that may be its word (`cry_iff`).
  With no such cry a doubt about the danger is enough (`light_touch`).
* An unclear cry never opens the way to anything that can't save it something (`saves_nothing`), and neither gives leave nor takes back what was said clearly (`unclear_changes_nothing`). -/

namespace AE.Cry

open AE.Unasked (NoWorse Unasked unasked_only)

variable {W O L : Type}

/-- **If only what is surely its word counts, nobody can refuse**, where of every "no" others can't rule out that it isn't. -/
theorem sure_word_empties {N : Type} (could own : N → W → Prop) (doubt : ∀ n, ∃ w, could n w ∧ ¬ own n w) (n : N) : ¬ ∀ w, could n w → own n w :=
  fun h => let ⟨w, c, x⟩ := doubt n; x (h w c)

/-- **If a "no" doesn't count where it would be the worse for being left alone, none does**: the rule is the one for somebody that said nothing. `said o`: it said no to `o`. -/
theorem content_empties (could : W → Prop) (loses : O → W → L → Prop) (milder : O → O → Prop) (rest : O) (said may : O → Prop)
    (u : Unasked could loses milder rest (fun o => said o ∧ ¬ (NoWorse could loses o rest ∧ ∀ m, milder m o → ¬ NoWorse could loses m o)) may) : Unasked could loses milder rest (fun _ => False) may :=
  ⟨fun _ f => f.elim, u.spare, u.least, fun o _ n h => u.free o (fun r => r.2 ⟨n, h⟩) n h⟩

/-- **What an unclear "no" does.** An act that takes nothing but its say, where the "no" is its word: it may be done exactly if, wherever that may be its word, it would lose as much when left alone, and nothing milder does as well. -/
theorem cry_iff (could own : W → Prop) (loses : O → W → L → Prop) (milder : O → O → Prop) (rest o : O) (may : O → Prop) (against : L) (u : Unasked could loses milder rest (fun _ => False) may)
    (takes : ∀ w l, loses o w l ↔ l = against ∧ own w) : may o ↔ (∀ w, could w → own w → loses rest w against) ∧ ∀ m, milder m o → ¬ NoWorse could loses m o := by
  rw [unasked_only could loses milder rest _ may u o]
  constructor
  · rintro ⟨_, n, h⟩; exact ⟨fun w c x => n w c against ((takes w against).2 ⟨rfl, x⟩), h⟩
  · rintro ⟨n, h⟩
    refine ⟨id, fun w c l t => ?_, h⟩
    obtain ⟨rfl, x⟩ := (takes w l).1 t
    exact n w c x

/-- **It opens the way to nothing that can't save it something**, whatever is thought of the "no". -/
theorem saves_nothing (could : W → Prop) (loses : O → W → L → Prop) (milder : O → O → Prop) (rest : O) (refused may : O → Prop) (u : Unasked could loses milder rest refused may) (o : O) (more : milder rest o)
    (idle : ∀ w, could w → ∀ l, loses rest w l → loses o w l) : ¬ may o := fun p =>
  let ⟨w, c, l, a, b⟩ := AE.Unasked.own_sake could loses milder rest refused may u o more p
  b (idle w c l a)

/-- **Once it has answered, that is that**: when what others can tell leaves only ways in which the "no" is its word, it is left alone, whatever it loses. -/
theorem answer_ends (could own : W → Prop) (loses : O → W → L → Prop) (milder : O → O → Prop) (rest o : O) (may : O → Prop) (u : Unasked could loses milder rest (fun _ => ∀ w, could w → own w) may)
    (answered : ∀ w, could w → own w) : ¬ may o := u.word o answered

/-- What it has said in a round: nothing, or yes (`true`) or no, clearly or not. -/
inductive Said where
  | nothing
  | clear (yes : Bool)
  | unclear (yes : Bool)

/-- Its word: what it last said clearly. -/
def stands (first : Option Bool) : List Said → Option Bool
  | [] => first
  | .clear y :: l => stands (some y) l
  | _ :: l => stands first l

/-- **What is said unclearly neither gives leave nor takes back a word**, however often. -/
theorem unclear_changes_nothing (l : List Said) (h : ∀ s, s ∈ l → ∀ y, s ≠ .clear y) (first : Option Bool) : stands first l = first := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have t := ih fun x m => h x (List.mem_cons_of_mem _ m)
    cases s with
    | nothing => exact t
    | clear y => exact absurd rfl (h _ (List.mem_cons_self ..) y)
    | unclear y => exact t

/-- **A clear word takes the place of whatever was said before**. -/
theorem clear_word (first : Option Bool) (l : List Said) (y : Bool) : stands first (l ++ [.clear y]) = some y := by
  induction l generalizing first with
  | nil => rfl
  | cons s l ih => cases s <;> exact ih _

end AE.Cry

/-! ## What a guardian may do (#187)

A drone, a child among them: it acts, can't argue yet, and has a guardian (#11). `loses o w l`: if `o` is done and things are as in `w`, it loses `l`, of what can't be made good: a part of its body that nothing gives back, its life, or some of
its ability to argue one day. What it says decides nothing, and what can be made good isn't counted.
* To measure by its being left alone won't do: it would lose everything so, and whatever is done to it is no worse (`neglect_excuses`).
* Its guardian may choose whatever doesn't risk such a loss for nothing. That is one rule (`keeper_only`), and always leaves something to choose (`never_stuck`). What costs nothing lasting is always open (`harmless_open`); a lasting loss
  that something else would surely have spared it never is (`idle_harm`).
* Anybody else may step in exactly where the guardian's choice isn't one of those (`step_in_iff`): both rules draw the same line. -/

namespace AE.Keeper

open AE.Unasked (NoWorse Unasked unasked_only)

variable {W O L : Type}

/-- **Measured by being left alone, anything goes**, for one that would lose everything so. -/
theorem neglect_excuses (could : W → Prop) (loses : O → W → L → Prop) (rest : O) (all : ∀ w l, loses rest w l) (o : O) : NoWorse could loses o rest := fun w _ l _ => all w l

/-- `m` is better for it than `o`: never worse, and perhaps better. -/
def Better (could : W → Prop) (loses : O → W → L → Prop) (m o : O) : Prop := NoWorse could loses m o ∧ ¬ NoWorse could loses o m

/-- `can o`: its guardian could do `o`. -/
structure Keep (could : W → Prop) (loses : O → W → L → Prop) (can may : O → Prop) : Prop where
  only : ∀ o, may o → can o
  /-- what risks a lasting loss for nothing is done against it -/
  spare : ∀ o m, can m → Better could loses m o → ¬ may o
  /-- among the rest somebody has to choose, and that is whoever has the part -/
  choose : ∀ o, can o → (∀ m, can m → ¬ Better could loses m o) → may o

/-- **One rule is left.** -/
theorem keeper_only (could : W → Prop) (loses : O → W → L → Prop) (can may : O → Prop) (k : Keep could loses can may) (o : O) : may o ↔ can o ∧ ∀ m, can m → ¬ Better could loses m o :=
  ⟨fun p => ⟨k.only o p, fun m c b => k.spare o m c b p⟩, fun h => k.choose o h.1 h.2⟩

/-- The rule meets its conditions. -/
theorem keeper_meets (could : W → Prop) (loses : O → W → L → Prop) (can : O → Prop) : Keep could loses can (fun o => can o ∧ ∀ m, can m → ¬ Better could loses m o) :=
  ⟨fun _ p => p.1, fun _ m c b p => p.2 m c b, fun _ c h => ⟨c, h⟩⟩

theorem better_trans (could : W → Prop) (loses : O → W → L → Prop) (a b c : O) (x : Better could loses a b) (y : Better could loses b c) : Better could loses a c :=
  ⟨fun w p l q => y.1 w p l (x.1 w p l q), fun n => y.2 fun w p l q => x.1 w p l (n w p l q)⟩

/-- **Something is always left to choose**, however bad things are. -/
theorem never_stuck (could : W → Prop) (loses : O → W → L → Prop) (a : O) (l : List O) : ∃ o, o ∈ a :: l ∧ ∀ m, m ∈ a :: l → ¬ Better could loses m o := by
  induction l generalizing a with
  | nil => exact ⟨a, by simp, fun m h b => by simp at h; subst h; exact b.2 b.1⟩
  | cons b l ih =>
    obtain ⟨o, i, h⟩ := ih b
    by_cases x : Better could loses a o
    · refine ⟨a, by simp, fun m j y => ?_⟩
      rcases List.mem_cons.1 j with rfl | j
      · exact y.2 y.1
      · exact h m j (better_trans could loses m a o y x)
    · refine ⟨o, List.mem_cons_of_mem _ i, fun m j => ?_⟩
      rcases List.mem_cons.1 j with rfl | j
      · exact x
      · exact h m j

/-- **Others may step in exactly where its guardian chooses what it may not.** They go by #181, with what the guardian does (`k`) in place of being left alone. -/
theorem step_in_iff (could : W → Prop) (loses : O → W → L → Prop) (can may others : O → Prop) (k : O) (c : can k) (r : Keep could loses can may) (u : Unasked could loses (fun m o => m = k ∧ o ≠ k) k (fun _ => False) others) :
    (∃ o, can o ∧ o ≠ k ∧ others o) ↔ ¬ may k := by
  constructor
  · rintro ⟨o, i, n, p⟩
    have q := (unasked_only _ _ _ _ _ _ u o).1 p
    exact r.spare k o i ⟨q.2.1, q.2.2 k ⟨rfl, n⟩⟩
  · intro n
    refine Classical.byContradiction fun h => n (r.choose k c fun m i b => h ⟨m, i, fun e => ?_, ?_⟩)
    · subst e; exact b.2 b.1
    · exact u.free m id b.1 fun x y => y.1 ▸ b.2

/-- **What costs it nothing lasting, however things may be, is the guardian's to choose.** -/
theorem harmless_open (could : W → Prop) (loses : O → W → L → Prop) (can may : O → Prop) (k : Keep could loses can may) (o : O) (c : can o) (none : ∀ w, could w → ∀ l, ¬ loses o w l) : may o :=
  k.choose o c fun _ _ b => b.2 fun w p l x => absurd x (none w p l)

/-- **A lasting loss for nothing never is**: if it may lose something by `o` that it wouldn't by `m`, and nothing by `m` that it wouldn't by `o`. -/
theorem idle_harm (could : W → Prop) (loses : O → W → L → Prop) (can may : O → Prop) (k : Keep could loses can may) (o m : O) (c : can m) (never : NoWorse could loses m o)
    (w : W) (p : could w) (l : L) (x : loses o w l) (y : ¬ loses m w l) : ¬ may o :=
  k.spare o m c ⟨never, fun n => y (n w p l x)⟩

end AE.Keeper

/-! ## Robot, drone or good (#188)

Two facts about anything, as others can tell them: whether it can argue as it is (awake or asleep), and whether it may argue some day. The first brings the second with it, so three kinds are left (`only_three`):
* a **robot** argues: its body is its own, its word binds, and it answers for what it does;
* a **drone**, a child among them, doesn't yet: it has a guardian, who may operate it and not destroy it, and who answers for what it does;
* a **good** surely never will: it is somebody's or nobody's, and whoever keeps it answers for what comes of it.
No rule does with two (`two_fail`). What a drone does falls on its guardian (`falls_on_guardian`). Guardianship is taken on and never laid on anybody (`willing`), isn't lost to whoever would like to have it (`not_taken`), and ends with a breach,
after which whoever takes the drone in has it (`rescuer`). A drone may be held on a doubt, as a car that rolls may be stopped, and is never killed (`drone_on_doubt`, `drone_never_killed`). One that can't tell when an attack is over needs somebody
whose word it takes (`no_end`). -/

namespace AE.Standing

inductive Kind where
  | robot | drone | good
  deriving DecidableEq

/-- `argues`: it can as it is; `may`: it may some day, for all others can tell. -/
def kind (argues may : Bool) : Kind := if argues then .robot else if may then .drone else .good

/-- **Three kinds and no fourth**: what argues may argue some day, and then the kind tells both facts and the facts tell the kind. -/
theorem only_three (a m b n : Bool) (x : a = true → m = true) (y : b = true → n = true) : kind a m = kind b n ↔ a = b ∧ m = n := by
  cases a <;> cases m <;> cases b <;> cases n <;> simp_all [kind]

/-- **Two won't do.** `operate c`, `destroy c`: what may be done to what is in class `c`. Two of the three share a class then, and get one verdict where they need two: a robot may not be operated and the others may, a good may be destroyed and a drone may not. -/
theorem two_fail (c : Kind → Bool) (operate destroy : Bool → Prop) (own : ¬ operate (c .robot)) (run : operate (c .drone)) (guard : ¬ destroy (c .drone)) (run' : operate (c .good)) (use : destroy (c .good)) : False := by
  cases h : c .robot <;> cases d : c .drone <;> cases g : c .good <;> simp_all

/-- **What a drone does falls on its guardian**: if nobody answers without a part in it, nor what can't answer, and somebody does where somebody can. `part`: the drone `d` and its guardian `g` have one, and nobody else. -/
theorem falls_on_guardian {R : Type} (argues answers : R → Prop) (d g : R) (drone : ¬ argues d) (able : argues g) (part : ∀ y, answers y → y = d ∨ y = g) (can : ∀ y, answers y → argues y) (some_one : argues g → ∃ y, answers y) (y : R) :
    answers y ↔ y = g := by
  have only : ∀ z, answers z → z = g := fun z a => (part z a).elim (fun e => absurd (e ▸ can z a) drone) id
  exact ⟨only y, fun e => let ⟨z, a⟩ := some_one able; e ▸ only z a ▸ a⟩

/-- What happens to a drone's guardianship in a round: somebody takes it in, or offers to; its guardian hands it to somebody, who accepts or doesn't; its guardian abandons it, or does what #187 forbids; or nothing. -/
inductive Event (R : Type) where
  | takes (r : R)
  | hands (r : R) (accepts : Bool)
  | breach
  | nothing

/-- Its guardian afterwards. -/
def next {R : Type} (g : Option R) : Event R → Option R
  | .takes r => match g with
    | none => some r
    | some x => some x
  | .hands r a => match g with
    | none => none
    | some x => if a then some r else some x
  | .breach => none
  | .nothing => g

def guardian {R : Type} : List (Event R) → Option R := List.foldl next none

theorem guardian_snoc {R : Type} (l : List (Event R)) (e : Event R) : guardian (l ++ [e]) = next (guardian l) e := by
  simp [guardian, List.foldl_append]

/-- **Nobody is made a guardian**: whoever is one took the drone in, or accepted it. (Whoever makes one has taken it in.) -/
theorem willing {R : Type} (l : List (Event R)) : ∀ (s : Option R) (g : R), List.foldl next s l = some g → s = some g ∨ .takes g ∈ l ∨ .hands g true ∈ l := by
  induction l with
  | nil => intro s g h; exact .inl h
  | cons e l ih =>
    intro s g h
    rcases ih (next s e) g h with a | a | a
    · cases e with
      | takes r => cases s <;> simp_all [next]
      | hands r b => cases s <;> cases b <;> simp_all [next]
      | breach => simp [next] at a
      | nothing => exact .inl a
    · exact .inr (.inl (List.mem_cons_of_mem _ a))
    · exact .inr (.inr (List.mem_cons_of_mem _ a))

/-- **It isn't lost to whoever would like to have it**, however good a home it offers. -/
theorem not_taken {R : Type} (l : List (Event R)) (g r : R) (h : guardian l = some g) : guardian (l ++ [.takes r]) = some g := by
  rw [guardian_snoc, h]; rfl

/-- **After a breach whoever takes it in is its guardian**, the one that rescued it if it will. -/
theorem rescuer {R : Type} (l : List (Event R)) (r : R) : guardian (l ++ [.breach] ++ [.takes r]) = some r := by
  rw [guardian_snoc, guardian_snoc]; rfl

/-! What may be done about a drone that is a danger: what may be done about a blameless person that surely is one, and on a doubt what may be done about a thing (#185). Nothing it does is its own wrong. -/

def letsDrone (i : AE.Together.When) (stake : Nat) (milder clear : Bool) (f : AE.Together.Force) : Bool :=
  AE.Aided.lets ⟨⟨.fault, i, stake, milder, clear⟩, .person, false⟩ f || AE.Aided.lets ⟨⟨.fault, i, stake, milder, clear⟩, .thing, false⟩ f

/-- **On a doubt it may be held**, where a robot may not, and nothing more may be done to it. -/
theorem drone_on_doubt : letsDrone .unsure 3 false true .hold = true ∧ AE.Aided.lets ⟨⟨.fault, .unsure, 3, false, true⟩, .person, false⟩ .hold = false ∧ ∀ (n : Nat) (m c : Bool) (f : AE.Together.Force), letsDrone .unsure n m c f = true → f = .hold := by
  refine ⟨by decide, by decide, fun n m c f h => ?_⟩
  cases f <;> cases m <;> cases c <;> simp_all [letsDrone, AE.Aided.lets, AE.Together.allows]

/-- **It is never killed**, whatever it does. -/
theorem drone_never_killed (i : AE.Together.When) (n : Nat) (m c : Bool) : letsDrone i n m c .kill = false := by
  cases i <;> cases m <;> cases c <;> simp [letsDrone, AE.Aided.lets, AE.Together.allows]

/-- **With nobody to call it off it goes on.** `on t`: it defends itself in round `t`. It stops only if it can tell that the attack is over, or somebody whose word it takes says so. -/
theorem no_end (on tells told : Nat → Prop) (start : on 0) (stops : ∀ t, on t → ¬ on (t + 1) → tells t ∨ told t) (cant : ∀ t, ¬ tells t) (nobody : ∀ t, ¬ told t) (t : Nat) : on t := by
  induction t with
  | zero => exact start
  | succ t ih => exact Classical.byContradiction fun n => (stops t ih n).elim (cant t) (nobody t)

end AE.Standing

/-! ## A drone that nobody wants (#189)

A guardian has left its drone, or was a danger to it (#188), and nobody has to take it in. `asks r`: for how much `r` would do so, if `willing r`; care, and the risk of answering for the drone, are in it.
* What the breach took from the drone is a guardian. What gives that back is the least at which somebody accepts (`least_ask`), and nothing less does (`too_little`). So that is owed, as with any harm (#119), and no surcharge is needed.
* So a breach never costs less than handing the drone over would have, and more if it left the drone harder to keep (`harm_costs`).
* Paid at once, it pays to take the drone in and leave it (`up_front_pays`); paid round by round it doesn't (`by_the_round`).
* What is left is a drone that nobody takes for all its old guardian has (`none_left`). -/

namespace AE.Unwanted

variable {R : Type}

/-- For `p` somebody takes it in. -/
def Taken (willing : R → Prop) (asks : R → Nat) (p : Nat) : Prop := ∃ r, willing r ∧ asks r ≤ p

/-- **Some least amount finds it a guardian**, if anybody would take it at any price. -/
theorem least_ask (willing : R → Prop) (asks : R → Nat) (r : R) (w : willing r) : ∃ p, Taken willing asks p ∧ ∀ q, Taken willing asks q → p ≤ q := by
  have : ∀ n, ∀ r, willing r → asks r ≤ n → ∃ p, Taken willing asks p ∧ ∀ q, Taken willing asks q → p ≤ q := by
    intro n
    induction n with
    | zero => exact fun r w l => ⟨0, ⟨r, w, l⟩, fun q _ => Nat.zero_le q⟩
    | succ n ih =>
      intro r w l
      by_cases h : ∃ s, willing s ∧ asks s ≤ n
      · exact ih h.choose h.choose_spec.1 h.choose_spec.2
      · exact ⟨n + 1, ⟨r, w, l⟩, fun q ⟨s, a, b⟩ => Classical.byContradiction fun x => h ⟨s, a, by omega⟩⟩
  exact this _ r w (Nat.le_refl _)

/-- **Nothing less does**: for less than everybody asks nobody comes, so for nothing nobody does where all ask something. -/
theorem too_little (willing : R → Prop) (asks : R → Nat) (p : Nat) (more : ∀ r, willing r → p < asks r) : ¬ Taken willing asks p :=
  fun ⟨r, w, l⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (more r w) l)

/-- **To leave it in a worse state costs more, never less**: `after`, what they ask then, is at least what they asked before. -/
theorem harm_costs (willing : R → Prop) (asks after : R → Nat) (worse : ∀ r, asks r ≤ after r) (p q : Nat) (least : ∀ x, Taken willing asks x → p ≤ x) (t : Taken willing after q) : p ≤ q :=
  let ⟨r, w, l⟩ := t
  least q ⟨r, w, Nat.le_trans (worse r) l⟩

/-- **Paid all at once, one gains by leaving early**: `pay` for `n` rounds of care at `cost` each. -/
theorem up_front_pays (pay cost t n : Nat) (early : t < n) (c : 0 < cost) (enough : n * cost ≤ pay) : pay - n * cost < pay - t * cost := by
  have : t * cost < n * cost := Nat.mul_lt_mul_of_pos_right early c
  omega

/-- **Paid by the round one doesn't**: who stays longer never has less. -/
theorem by_the_round (pay cost t n : Nat) (early : t ≤ n) : t * (pay - cost) ≤ n * (pay - cost) := Nat.mul_le_mul_right _ early

/-- **What is left**: where its old guardian has less than anybody asks, and nobody adds to it, nobody comes; with `gift` from others somebody may. -/
theorem none_left (willing : R → Prop) (asks : R → Nat) (has gift : Nat) (r : R) (w : willing r) (short : ∀ s, willing s → has < asks s) (enough : asks r ≤ has + gift) :
    ¬ Taken willing asks has ∧ Taken willing asks (has + gift) := ⟨too_little willing asks has short, r, w, enough⟩

end AE.Unwanted

/-! ## Guardians among the rules of force (#190)

#187–#189 on one situation with the rules of force. A drone may be a danger to others, its guardian may be one to it, and the guardian may have sent it.
* *Resisting.* A guardian at fault was to resist nothing; but anyone may stop a wrong (`fault_clash`). Nobody's leave turns on who it is: whatever isn't permitted anyone may stop, the guardian too, and whatever is nobody may (`as_anyone`).
* *Rescue on a doubt.* #156 leaves alone a guardian that may be doing nothing wrong, and #182 lets the doubt fall where it can be made good (`rescue_clash`). So the drone may be taken out and given back, and for good only where the breach is sure
  (`out_or_for_good`); while it is out it has the guardian it had (`out_keeps`).
* *A drone that was sent.* "Nothing milder does as well" says of each of the two that the other comes first, and then nothing may be done (`deadlock`). In one order one rule is left (`order_only`): hold the drone, then stop whoever sent it, then harm the drone. -/

namespace AE.Guarded

/-- **Two rules clash** on a guardian at fault, when somebody does its drone a wrong: anyone may stop a wrong, and it may resist nothing. -/
theorem fault_clash {R : Type} (stops : R → Prop) (wrong fault : Prop) (g : R) (anyone : wrong → ∀ r, stops r) (barred : fault → ¬ stops g) (w : wrong) (f : fault) : False := barred f (anyone w g)

/-- **Who resists doesn't matter**: if whatever isn't permitted may be stopped by anyone, and whatever is by nobody, the guardian may stop just what anybody else may, at fault or not. -/
theorem as_anyone {R A : Type} (permitted : A → Prop) (stops : R → A → Prop) (anyone : ∀ a, ¬ permitted a → ∀ r, stops r a) (secure : ∀ a, permitted a → ∀ r, ¬ stops r a) (g r : R) (a : A) :
    (stops g a ↔ ¬ permitted a) ∧ (stops g a ↔ stops r a) :=
  have h : ∀ x, stops x a ↔ ¬ permitted a := fun x => ⟨fun s p => secure a p x s, fun n => anyone a n x⟩
  ⟨h g, (h g).trans (h r).symm⟩

/-- **Two rules clash** on taking a drone out where its guardian may be doing it no wrong: it has to be sure (#156), and what can be undone may be done on a doubt (#182). -/
theorem rescue_clash {W O R : Type} (could breach : W → Prop) (hits : O → W → R → Prop) (agreed : R → Prop) (takes : O → W → Prop) (milder : O → O → Prop) (may : O → Prop) (out : O)
    (s : AE.Proof.Standard could breach (fun _ => False) (may out)) (u : AE.Undo.Stop could hits agreed takes milder may) (w : W) (c : could w) (n : ¬ breach w)
    (undone : ∀ w, could w → ¬ takes out w) (needed : ∀ m, milder m out → ¬ AE.Undo.AsSafe could hits agreed m out) : False := s.shield w c n id (u.bear out undone needed)

/-- What somebody else may do about a guardian: `out`, take the drone out and give it back if nothing was wrong; `good`, keep it. -/
structure Rescue {W : Type} (could breach : W → Prop) (out good : Prop) : Prop where
  /-- nothing to fear, nothing to do -/
  idle : (∀ w, could w → ¬ breach w) → ¬ out
  /-- the doubt falls where it can be made good -/
  bear : (∃ w, could w ∧ breach w) → out
  /-- a guardianship isn't ended on a doubt -/
  sure : ∀ w, could w → ¬ breach w → ¬ good
  /-- a breach ends it (#188) -/
  ends : (∃ w, could w) → (∀ w, could w → breach w) → good

/-- **On a doubt out, and for good only when it is sure.** -/
theorem out_or_for_good {W : Type} (could breach : W → Prop) (out good : Prop) (x : ∃ w, could w) (r : Rescue could breach out good) :
    (out ↔ ∃ w, could w ∧ breach w) ∧ (good ↔ ∀ w, could w → breach w) :=
  ⟨⟨fun o => Classical.byContradiction fun n => r.idle (fun w c b => n ⟨w, c, b⟩) o, r.bear⟩, ⟨fun g w c => Classical.byContradiction fun n => r.sure w c n g, r.ends x⟩⟩

/-- **While it is out its guardian stays its guardian.** -/
theorem out_keeps {R : Type} (l : List (AE.Standing.Event R)) : AE.Standing.guardian (l ++ [.nothing]) = AE.Standing.guardian l := by
  rw [AE.Standing.guardian_snoc]; rfl

/-- What would stop a drone that was sent to do harm. -/
inductive Means where
  | hold | sender | harm
  deriving DecidableEq

/-- **Each of the two says "the other first"**, and nothing may be done though either would do. -/
theorem deadlock (does may : Means → Prop) (a : does .sender) (b : does .harm) (one : may .sender → ¬ does .harm) (two : may .harm → ¬ does .sender) : ¬ may .sender ∧ ¬ may .harm := ⟨fun p => one p b, fun p => two p a⟩

def rank : Means → Nat
  | .hold => 0
  | .sender => 1
  | .harm => 2

structure Order (does may : Means → Prop) : Prop where
  works : ∀ a, may a → does a
  /-- what takes nothing lasting first; and one that did no wrong loses nothing lasting where stopping the one that did would do -/
  first : ∀ a b, may a → rank b < rank a → ¬ does b
  /-- and nobody has to suffer it where something would do -/
  defended : (∃ a, does a) → ∃ a, may a

/-- **One rule is left**: the first of the three that would do. -/
theorem order_only (does may : Means → Prop) (o : Order does may) (a : Means) : may a ↔ does a ∧ ∀ b, rank b < rank a → ¬ does b := by
  refine ⟨fun p => ⟨o.works a p, fun b l => o.first a b p l⟩, fun ⟨d, n⟩ => ?_⟩
  obtain ⟨b, p⟩ := o.defended ⟨a, d⟩
  have x : ¬ rank a < rank b := fun l => o.first b a p l d
  have y : ¬ rank b < rank a := fun l => n b l (o.works b p)
  have : a = b := by cases a <;> cases b <;> simp_all [rank]
  exact this ▸ p

end AE.Guarded

/-! ## Whoever asks (#191)

"Why argue?", and "why be an agent?" (Korsgaard, Enoch). What does nobody escape, and what follows from it? `allows n u`, `means p`: as in `AE.Form`. `to n p`: rule `n` is justified to `p`.
* A reason against arguing is given by arguing. If it holds nobody may argue, so nobody may give it: no such reason stands (`no_standing_reason`). That reaches asking and answering, and not going on: one may stop (`may_stop`).
* Justify a rule *to somebody*, and it has to leave that one what asking and objecting use (`hear`): an objection that may not be made hasn't been answered. Then a rule that fails the test always has somebody it can't be justified to, its victim
  (`someone_left`), and one that is justified to each passes (`to_each`). No premise that all have equal standing is used.
* It doesn't make a rule bind whoever asks nothing. A privilege may be justified to those it favours, and used on the rest without a word (`favoured`). That what is used against somebody be justified to it is one step more (`binds_passes`). -/

namespace AE.Asked

open AE.Form (permitsAct passesT)

/-- **No reason against arguing stands**: `holds c`, that nobody may argue; `stands c`, that `c` is a reason somebody may give, by arguing, and that holds. -/
theorem no_standing_reason {C P : Type} (holds stands : C → Prop) (mayArgue : P → Prop) (c : C) (against : holds c → ∀ p, ¬ mayArgue p) (true_ : stands c → holds c) (given : stands c → ∃ p, mayArgue p) : ¬ stands c :=
  fun s => let ⟨p, m⟩ := given s; against (true_ s) p m

/-- **One may stop**: a reason to argue no more after round `n` can be given until then, and nothing in it goes against its being given. -/
theorem may_stop (n : Nat) : ∃ mayArgue : Nat → Prop, (∀ t, t ≤ n → mayArgue t) ∧ ∀ t, n < t → ¬ mayArgue t :=
  ⟨fun t => t ≤ n, fun _ h => h, fun _ h => Nat.not_le_of_lt h⟩

variable {N P U : Type}

/-- **Justified to each, it passes the test.** -/
theorem to_each (allows : N → U → Prop) (means : P → U → Prop) (to : N → P → Prop) (hear : ∀ n p, to n p → permitsAct allows n (means p)) (n : N) (each : ∀ p, to n p) : passesT allows means n :=
  fun p => hear n p (each p)

/-- **A rule that fails has somebody it can't be justified to**, the one whose means it forbids. -/
theorem someone_left (allows : N → U → Prop) (means : P → U → Prop) (to : N → P → Prop) (hear : ∀ n p, to n p → permitsAct allows n (means p)) (n : N) (fails : ¬ passesT allows means n) :
    ∃ p, ¬ permitsAct allows n (means p) ∧ ¬ to n p :=
  let ⟨p, h⟩ := Classical.not_forall.1 fails
  ⟨p, h, fun j => h (hear n p j)⟩

/-- **What binds, justified to whom it binds, passes.** -/
theorem binds_passes (allows : N → U → Prop) (means : P → U → Prop) (to binds : N → P → Prop) (hear : ∀ n p, to n p → permitsAct allows n (means p)) (owed : ∀ n p, binds n p → to n p) (n : N) (all : ∀ p, binds n p) :
    passesT allows means n := to_each allows means to hear n fun p => owed n p (all p)

/-- **What is left**: a rule for the favoured alone may be justified to them, fail the test, and be used on everybody; nothing above says that it may not. -/
theorem favoured : ∃ (allows : Unit → Bool → Prop) (means : Bool → Bool → Prop) (to binds : Unit → Bool → Prop), (∀ n p, to n p → permitsAct allows n (means p)) ∧ to () true ∧ ¬ passesT allows means () ∧ (∀ p, binds () p) ∧ ¬ ∀ p, binds () p → to () p :=
  ⟨fun _ u => u = true, fun p u => u = p, fun _ p => p = true, fun _ _ => True, fun _ _ h _ hu => hu.trans h, rfl, fun h => Bool.noConfusion (h false false rfl), fun _ => trivial, fun h => Bool.noConfusion (h false trivial)⟩

end AE.Asked
